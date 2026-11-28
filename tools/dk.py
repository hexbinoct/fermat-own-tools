"""Run things inside the fermat-lean container.

  python tools/dk.py up            build image + start container (idempotent)
  python tools/dk.py sh "<cmd>"    run a shell command in /work
  python tools/dk.py build [tgt]   lake build
  python tools/dk.py lean <file>   check one file (path relative to project root)
"""
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
NAME = "fermat-lean"


def run(args, **kw):
    return subprocess.run(args, **kw).returncode


def up():
    rc = run(["docker", "build", "-t", NAME, str(ROOT)])
    if rc:
        return rc
    running = subprocess.run(
        ["docker", "ps", "-q", "-f", f"name=^{NAME}$"], capture_output=True, text=True
    ).stdout.strip()
    if running:
        return 0
    run(["docker", "rm", "-f", NAME], capture_output=True)
    return run([
        "docker", "run", "-d", "--name", NAME,
        "-v", f"{ROOT.as_posix()}:/work",
        "-v", "fermat-lake:/work/.lake",
        "-v", "fermat-elan:/root/.elan",
        NAME,
    ])


def sh(cmd):
    return run(["docker", "exec", "-w", "/work", NAME, "bash", "-lc", cmd])


def main():
    if len(sys.argv) < 2:
        print(__doc__)
        return 2
    op, rest = sys.argv[1], sys.argv[2:]
    if op == "up":
        return up()
    if op == "sh":
        return sh(" ".join(rest))
    if op == "build":
        return sh("lake build " + " ".join(rest))
    if op == "lean":
        return sh("lake env lean " + " ".join(rest))
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
