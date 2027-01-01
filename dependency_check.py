"""Read-only checks for the Git packages pinned in lake-manifest.json."""
import json
import subprocess
from pathlib import Path


def check_dependencies(command, phase, root=Path(".")):
    for package in json.loads((root / "lake-manifest.json").read_text())["packages"]:
        name = package["name"]
        directory = root / ".lake/packages" / name
        if not (directory / ".git").exists():
            raise SystemExit(f"Missing Git checkout for {name}. Run lake exe cache get first.")
        git = ("git", "--no-optional-locks", "-C", str(directory))
        rev = command(f"{phase}-rev-{name}", *git, "rev-parse", "HEAD").strip()
        if rev != package["rev"]:
            raise SystemExit(f"Dependency mismatch: {name}")
        # Reject index flags that can hide edits from git diff.
        flags = command(f"{phase}-flags-{name}", *git, "ls-files", "-v", "-z")
        if any(entry and not entry.startswith("H ") for entry in flags.split("\0")):
            raise SystemExit(f"Unexpected index flags in {name}")
        for layer, args in (("index", ["--cached", "HEAD"]), ("worktree", [])):
            command(f"{phase}-{layer}-{name}", *git, "diff", "--no-ext-diff",
                    "--ignore-submodules=none", "--quiet", *args, "--")
        paths = command(f"{phase}-extra-{name}", *git, "ls-files", "--others",
                        "--exclude-standard", "-z", "--", "*.lean", "lakefile.toml",
                        "lake-manifest.json", "lean-toolchain")
        if paths:
            raise SystemExit(f"Untracked Lean sources or configuration in {name}")


if __name__ == "__main__":
    def run(label, *args):
        try:
            return subprocess.check_output(args, text=True)
        except subprocess.CalledProcessError as error:
            raise SystemExit(f"Dependency check failed: {label}") from error

    check_dependencies(run, "check")
    print("Pinned dependency check passed")
