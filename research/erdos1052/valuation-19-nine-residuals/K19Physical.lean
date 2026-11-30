import K19CandidateAdapter
import K19MiddleKeyTree
import K19FineNumbers

namespace Official1783Nineteen
open Finset JointSearch K19Middle K19FineTransport

structure Physical (P T : Finset ℕ) (a e d : ℕ) : Prop where
  primes : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257
  balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)
  required : JointOuterInventory.mandatoryCore .present1783 ⊆ P
  subset : T⊆P
  closure : ∀p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T)
  pos : 0<d
  upper : d≤524288
  near : ∀s : Bool, let center := if s then 2/ratio d else ratio d;
                     center-radius < euler (fibreSide P T s) ∧ euler (fibreSide P T s) < center+radius

def Rejects (keys : Keys) := ∀{P T a e d}, Physical P T a e d → keys.has (KeyTree.key d)≠true
def FineRejects := ∀{P T a e d}, Physical P T a e d → ∀z∈boxes,z.1=d → False

theorem of_partition_rejections (u v w : Keys)
    (partition : ∀{d}, d∈K19Mandatory.candidates →
      ((u.has (KeyTree.key d)=true ∨ v.has (KeyTree.key d)=true) ∨ w.has (KeyTree.key d)=true) ∨ ∃z∈boxes,z.1=d)
    (cut8 : Rejects u) (cut11 : Rejects v) (cut13 : Rejects w) (fine : FineRejects) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2.H2 := by
  apply of_no_candidate
  intro a e P primes balance required win
  obtain ⟨T,sub,edge,d,mem,pos,upper,near⟩ := win
  have physical : Physical P T a e d := ⟨primes,balance,required,sub,edge,pos,upper,near⟩
  rcases partition mem with ((x|x)|x)|⟨z,zmem,h⟩
  · exact cut8 physical x
  · exact cut11 physical x
  · exact cut13 physical x
  · exact fine physical z zmem h

#print axioms of_partition_rejections
end Official1783Nineteen
