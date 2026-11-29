import K19CoefficientBuild
import K19Frozen13
namespace K19Middle.Frozen13.Compact
open Bits Eager Fragments
def seed := (next I (next I (next I (next I (next I (next I (rootState [false,true,false,false]) 7927 none) 8191 (some true)) 8221 none) 16381 none) 16447 (some false)) 19531 none)
theorem cut : Closed I LiteralKeys.keys13 seed :=
  K19Coefficient.verify I _ 11 8 (by decide) (by decide) (by decide) seed (.split 32887 .close .close (.invalid true)) (by decide +kernel)
#print axioms cut
end K19Middle.Frozen13.Compact
