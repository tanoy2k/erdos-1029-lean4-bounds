import Ramsey
import Lean.Util.CollectAxioms
/-! Enumerates every constant defined by the `Ramsey` modules from the compiled environment and
collects its axioms. One tab-separated line per constant. -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`Ramsey).isPrefixOf m then names := names ++ d.constNames
  names := names.qsort (fun a b => a.toString < b.toString)
  for n in names do
    let some i := env.getModuleIdxFor? n | continue
    let some c := env.find? n | continue
    let kind := match c with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM"
      | .opaqueInfo _ => "opaque" | _ => "other"
    let src := (← liftCoreM (findDeclarationRanges? n)).isSome && !n.isInternalDetail
    let ax ← liftCoreM (collectAxioms n)
    let ty ← liftTermElabM (do
      let f ← Meta.ppExpr c.type
      return (f.pretty 100000).replace "\n" " ")
    IO.println s!"DECL\t{n}\t{env.header.moduleNames[i.toNat]!}\t{kind}\t{if src then "source" else "generated"}\t{c.isUnsafe}\t{ax.toList}\t{ty}"
