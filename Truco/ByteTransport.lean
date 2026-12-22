import Truco.ByteJson

namespace Truco.Transport

/-- Compatibility entry point for callers with an already decoded string.
Use ByteJson.parse directly when invalid UTF-8 must be observable. -/
def parse (s : String) : Option Lean.Json := ByteJson.parse s.toUTF8

end Truco.Transport
