"""Independently check the cyclic count and both D(19) reductions."""

import subprocess
from tempfile import TemporaryDirectory

from reproduce import compile_program


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    with TemporaryDirectory() as wd:
        for name in ["interval", "antichains", "cyclic"]:
            binary = compile_program(name, wd)
            cases = (
                [(10, 292592830), (11, 33388212861123)]
                if name == "cyclic"
                else [(4, 565778083), (5, 7176737245531651)]
            )
            for n, expected in cases:
                output = subprocess.run(
                    [binary, str(n)], check=True, text=True, stdout=subprocess.PIPE
                ).stdout.strip()
                if name == "cyclic":
                    value = int(output.split("cyclic=")[1].split()[0])
                elif name == "interval":
                    value = int(output.split()[0])
                else:
                    value = int(output.split()[-2])
                assert value == expected, output
                print(name, n, output, flush=True)


if __name__ == "__main__":
    main()
