import Lake
open Lake DSL

package truco_engine_formal where
  version := v!"0.1.0"
  moreLeanArgs := #["-s", "131072"]
  leanOptions := #[⟨`warningAsError, true⟩]

-- include_str reads at elaboration time. Give Lake the same inputs, including
-- generated witnesses, so a warm build traces bytes rather than timestamps.
target rustInputs pkg : Unit := do
  let dir := pkg.dir / ".lake"
  let location := dir / "engine-path"
  let engine := System.FilePath.mk (← IO.FS.readFile location)
  unless engine.isAbsolute do error "Run proof_inputs.py to configure the Rust checkout"
  let files ← (engine / "crates/truco-engine/src").walkDir
  Job.async do
    for path in #[location, engine / "Cargo.lock", pkg.dir / "oracle.rs"] do
      addTrace (← computeTrace path)
    for path in files.qsort (toString · < toString ·) do
      if path.extension == some "rs" then
        addPureTrace path.toString
        addTrace (← computeTrace path)
    for file in #["hex.mir", "rules.mir", "serde_json/src/de.rs", "serde_json/src/read.rs",
                  "serde_json/src/number.rs", "serde_json/src/value/de.rs",
                  "serde_core/src/de/impls.rs", "serde_core/src/de/mod.rs"] do
      addTrace (← computeTrace (dir / file))

lean_lib TrucoRust where
  needs := #[`@/rustInputs]

@[default_target]
lean_lib Truco
