/-- The absolute checkout selected by proof_inputs.py for this build. -/
def Truco.RustInputs.root : System.FilePath := System.FilePath.mk (include_str ".lake/engine-path")
