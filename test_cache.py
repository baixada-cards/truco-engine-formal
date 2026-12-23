"""Exercise the actual Lake target in an isolated project with tiny inputs."""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest


class WarmBuild(unittest.TestCase):
    def test_external_inputs(self):
        with TemporaryDirectory() as tmp:
            project = Path(tmp) / "proofs"
            project.mkdir()
            for name in ("lakefile.lean", "lean-toolchain", "TrucoRust.lean"):
                shutil.copyfile(Path(__file__).parent / name, project / name)
            engine = Path(tmp) / "custom Rust directory"
            src = engine / "crates/truco-engine/src/state.rs"
            src.parent.mkdir(parents=True)
            src.write_text("A")
            (engine / "Cargo.lock").write_text("lock")
            (project / "oracle.rs").write_text("oracle")
            lake = project / ".lake"
            for file in ("hex.mir", "rules.mir", "serde_json/src/de.rs",
                         "serde_json/src/read.rs", "serde_json/src/number.rs",
                         "serde_json/src/value/de.rs", "serde_core/src/de/impls.rs",
                         "serde_core/src/de/mod.rs"):
                (lake / file).parent.mkdir(parents=True, exist_ok=True)
                (lake / file).write_text("A")
            (lake / "engine-path").write_text(str(engine))
            (project / "Truco.lean").write_text('''import TrucoRust
example : (include_str (Truco.RustInputs.root / "crates/truco-engine/src/state.rs")) = "A" := by rfl
example : (include_str ".lake/rules.mir") = "A" := by rfl
''')

            def build(ok=True):
                result = subprocess.run(["lake", "build"], cwd=project, text=True,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                self.assertEqual(result.returncode == 0, ok, result.stdout)
                return result.stdout

            build()
            output = lake / "build/lib/lean/Truco.olean"
            stamp = output.stat().st_mtime_ns
            build()
            self.assertEqual(output.stat().st_mtime_ns, stamp)
            for path in (src, lake / "rules.mir"):
                times = path.stat()
                path.write_text("B")
                os.utime(path, ns=(times.st_atime_ns, times.st_mtime_ns))
                self.assertIn("rfl", build(False))
                path.write_text("A")
                build()
            src.rename(src.with_name("renamed.rs"))
            self.assertIn("state.rs", build(False))
