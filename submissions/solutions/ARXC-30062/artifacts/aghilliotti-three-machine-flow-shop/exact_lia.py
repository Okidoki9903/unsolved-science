"""Minimal optional libz3 wrapper for exact SMT-LIB integer arithmetic replay."""

from ctypes import CDLL, c_char_p, c_int, c_void_p
from ctypes.util import find_library
from functools import lru_cache


@lru_cache(maxsize=1)
def _library():
    name = find_library("z3")
    if name is None:
        raise RuntimeError("optional ranked replay needs libz3")
    lib = CDLL(name)
    for func, restype, argtypes in (
        ("Z3_mk_config", c_void_p, ()),
        ("Z3_del_config", None, (c_void_p,)),
        ("Z3_mk_context", c_void_p, (c_void_p,)),
        ("Z3_del_context", None, (c_void_p,)),
        ("Z3_mk_solver", c_void_p, (c_void_p,)),
        ("Z3_solver_inc_ref", None, (c_void_p, c_void_p)),
        ("Z3_solver_dec_ref", None, (c_void_p, c_void_p)),
        ("Z3_solver_from_string", None, (c_void_p, c_void_p, c_char_p)),
        ("Z3_solver_check", c_int, (c_void_p, c_void_p)),
    ):
        implementation = getattr(lib, func)
        implementation.restype = restype
        implementation.argtypes = argtypes
    return lib


def satisfiable(formula):
    lib = _library()
    config = lib.Z3_mk_config()
    context = lib.Z3_mk_context(config)
    lib.Z3_del_config(config)
    solver = lib.Z3_mk_solver(context)
    lib.Z3_solver_inc_ref(context, solver)
    try:
        lib.Z3_solver_from_string(context, solver, formula.encode("ascii"))
        value = lib.Z3_solver_check(context, solver)
        if not value:
            raise RuntimeError("Z3 returned unknown for an exact integer system")
        return value > 0
    finally:
        lib.Z3_solver_dec_ref(context, solver)
        lib.Z3_del_context(context)
