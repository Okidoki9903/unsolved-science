"""Read the pinned archives as data, with no imports or calls to archived classes."""
import io
import pickle
import pickletools

import numpy as np

# Protocol-4 operators present in these particular source blobs. In particular, the
# interpreter cannot resolve an extension from a previously populated extension cache.
OPERATORS = set("""
PROTO FRAME MEMOIZE BINGET LONG_BINGET
MARK SHORT_BINUNICODE STACK_GLOBAL EMPTY_TUPLE NEWOBJ EMPTY_DICT
NONE EMPTY_LIST SETITEM SETITEMS APPEND APPENDS BUILD REDUCE TUPLE TUPLE1 TUPLE2
TUPLE3 BINBYTES SHORT_BINBYTES BININT BININT1 BININT2 NEWTRUE NEWFALSE STOP
""".split())


class Record:
    """Inert substitute for every class or function named by the archive."""
    def __new__(cls, *args):
        record = super().__new__(cls)
        record.args = args
        record.state = None
        return record

    def __setstate__(self, state):
        self.state = state

    def __call__(self, *args):
        # Old pandas block construction uses a serialized functools.partial.
        return Record(*args)


class DataReader(pickle.Unpickler):
    def find_class(self, module, name):
        return type(name, (Record,), {"symbol": (module, name)})


def numeric_buffer(array, kind):
    _, shape, dtype, fortran, payload = array.state
    assert dtype.args[0] == kind and dtype.state[1] == "<" and not fortran
    if kind == "M8":
        assert dtype.state[-1][1] == (b"ns", 1, 1, 1)
    assert isinstance(payload, bytes) and len(payload) == int(np.prod(shape)) * 8
    return np.frombuffer(payload, dtype="<i8").copy()


def arm_frame(frame):
    assert frame.symbol == ("pandas.core.frame", "DataFrame")
    blocks, (columns, index) = frame.state["_mgr"].args
    block, = blocks
    assert columns.args[1]["data"].state[-1] == ["Historic Glucose(mg/dL)"]
    assert index.args[1]["name"] == "Meter Timestamp"
    assert index.args[1]["data"].state[2] in ({}, {"_freq": None})
    timestamps = numeric_buffer(index.args[1]["data"].state[1], "M8")
    values = numeric_buffer(block.args[0], "i8")
    assert len(timestamps) == len(values)
    assert np.all(timestamps != np.iinfo(np.int64).min)
    assert np.all(timestamps % 1_000_000_000 == 0)
    return list(zip((timestamps // 1_000_000_000).tolist(), values.tolist()))


def full_arms(data):
    unknown = {op.name for op, arg, pos in pickletools.genops(data)} - OPERATORS
    if unknown:
        raise ValueError(f"Source has different serialization operators: {sorted(unknown)}")
    left, right = DataReader(io.BytesIO(data)).load()
    assert left.symbol == right.symbol == ("patient", "Patient")
    return [arm_frame(arm.state["GenData"]) for arm in (left, right)]


def stored_daily_arms(data):
    """Independent byte-stream walk of the separate daily frames, without unpickling."""
    import struct
    arms = []
    label_memos = {}
    next_memo = 0
    mode = last = None
    for op, arg, _ in pickletools.genops(data):
        if op.name == "MEMOIZE":
            if last in ("GenData", "DayData", "trainData"):
                label_memos[next_memo] = last
            next_memo += 1
        last = arg if op.name == "SHORT_BINUNICODE" else None
        label = label_memos.get(arg) if op.name in ("BINGET", "LONG_BINGET") else last
        if label in ("GenData", "DayData", "trainData"):
            mode = label
            if label == "DayData":
                arms.append([])
        if mode == "DayData" and op.name in ("SHORT_BINBYTES", "BINBYTES"):
            if len(arg) in (1, 2):  # ndarray reconstruction tag or nanosecond unit
                assert arg in (b"b", b"ns")
                continue
            assert len(arg) % 8 == 0
            arms[-1].append([i for (i,) in struct.iter_unpack("<q", arg)])
    assert len(arms) == 2
    decoded = []
    for buffers in arms:
        assert len(buffers) % 2 == 0
        rows = []
        for values, times in zip(buffers[::2], buffers[1::2]):
            assert len(values) == len(times) and all(t % 10**9 == 0 for t in times)
            assert len({t // (86400 * 10**9) for t in times}) == 1
            rows.extend((t // 10**9, v) for t, v in zip(times, values))
        decoded.append(rows)
    return decoded
