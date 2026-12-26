"""Check the bundled Lean entry points and their local imports."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


SOURCE_DIR = Path(__file__).resolve().parent
ROOTS = (
    "BM4Preorder",
    "BM4ReturnBridge",
    "ReadyRecordSearch",
    "AppliedCanonicalRectangles",
    "AppliedArityLocalLaws",
    "BM4Transport",
    "BM4TwoLevelReturns",
    "BM4RegroupedReturns",
    "BM4CutWitness",
    "BM4MinimalLists",
    "BM4MinimalIteration",
    "PtyxOmega",
    "PtyxNullaryOmega",
)
CORE = {"Init", "Lean", "Std"}
WITHOUT_CHOICE = {
    "ReadyRecordSearch", "AppliedCanonicalRectangles",
    "AppliedArityLocalLaws", "BM4MinimalLists", "BM4MinimalIteration",
}


def check(build_dir):
    compiled = set()
    env = {**os.environ, "LEAN_PATH": str(build_dir)}

    def visit(module):
        if module in compiled:
            return
        source = SOURCE_DIR.joinpath(*module.split(".")).with_suffix(".lean")
        for line in source.read_text().splitlines():
            if line.startswith("import "):
                for dependency in line.split()[1:]:
                    if dependency.split(".")[0] not in CORE:
                        visit(dependency)
        result = subprocess.run(
            ["lean", "-DwarningAsError=true", "--root", str(SOURCE_DIR),
             "-o", str(build_dir / f"{module}.olean"), str(source)],
            env=env, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, check=False,
        )
        if result.returncode or "sorryAx" in result.stdout:
            raise SystemExit(f"{module} failed\n{result.stdout}")
        if module in WITHOUT_CHOICE and "Classical.choice" in result.stdout:
            raise SystemExit(f"{module} uses classical choice\n{result.stdout}")
        if module in ROOTS:
            print(f"Checked {module}", flush=True)
            print(result.stdout, end="", flush=True)
        compiled.add(module)

    for module in ROOTS:
        visit(module)
    proposed = SOURCE_DIR.parent / "LeanProposedFileList.txt"
    expected = {f"src/{m.replace('.', '/')}.lean" for m in compiled}
    if set(proposed.read_text().splitlines()) != expected:
        raise SystemExit("The Lean import closure differs from the file list.")
    print(f"Checked all {len(compiled)} Lean modules.")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="v03-lean-") as temporary:
        check(Path(temporary))
