import JointSearchArcs

/-! Sparse balanced lookup for the supplied ordinary child edges. All
arithmetic attached to a traversed edge is certified in the kernel. -/
namespace JointSearch
open Finset

inductive ArcTable where
  | leaf
  | node (left : ArcTable) (label : ℕ) (kids : List ℕ) (right : ArcTable)
deriving Inhabited

def ArcTable.get (p : ℕ) : ArcTable → List ℕ
  | .leaf => []
  | .node l q vs r => if p<q then l.get p else if p=q then vs else r.get p

def ArcTable.check (prime : ℕ→Bool) : ArcTable → Bool
  | .leaf => true
  | .node l p vs r => l.check prime && vs.all (fun q =>
      prime q && decide (q≠2 ∧ q≠257 ∧ q≤p ∧ q∣p+1)) && r.check prime

theorem ArcTable.get_valid (t : ArcTable) {prime : ℕ→Bool} (pr : ∀ q, prime q=true → q.Prime)
    (ok : t.check prime=true) {p q : ℕ} (h : q∈t.get p) :
    q.Prime ∧ q≠2 ∧ q≠257 ∧ q≤p ∧ q∣p+1 := by
  induction t with
  | leaf => simp [get] at h
  | node l b cs r il ir =>
    simp only [check,Bool.and_eq_true] at ok
    simp only [get] at h
    split at h
    · exact il ok.1.1 h
    split at h
    · rename_i eq
      subst p
      have hb := List.all_eq_true.mp ok.1.2 q h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
      exact ⟨pr q hb.1,hb.2⟩
    · exact ir ok.2 h

def ArcTable.graph (t : ArcTable) (pool : List ℕ) : Graph :=
  arcGraph pool (fun p => (t.get p).toFinset)

#print axioms ArcTable.get_valid
end JointSearch
