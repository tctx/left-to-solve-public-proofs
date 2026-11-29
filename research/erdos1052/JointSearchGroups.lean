import JointSearchSound

namespace JointSearch
open Finset

def emptyBox (pool : List ℕ) : Box := ⟨fun _ => ∅,fun _ => pool.toFinset⟩

def selectGroup (G : Graph) (s : Bool) : List ℕ → Box → Box
  | [],Q => Q
  | v::vs,Q => selectGroup G s vs (select G Q s v)

private theorem selectGroup_sound {G B} (W : Model G B) {s : Bool} (vs : List ℕ) {Q : Box}
    (all : ∀ v∈vs, v∈W.X s) (fit : Fits W.X Q) : Fits W.X (selectGroup G s vs Q) := by
  induction vs generalizing Q with
  | nil => exact fit
  | cons v vs ih =>
    exact ih (fun x hx => all x (List.mem_cons_of_mem v hx))
      (select_sound W fit (all v List.mem_cons_self))

inductive Coverage where
  | close (tr : Trace)
  | next (left right : Coverage)
deriving Repr

def cover (G : Graph) (B : Bounds) (Q : Box) (gs : List (List ℕ)) : Coverage → Bool
  | .close tr => verify G B Q tr
  | .next l r =>
    match gs with
    | [] => false
    | g::rest => cover G B (selectGroup G false g Q) rest l &&
                  cover G B (selectGroup G true g Q) rest r

theorem cover_sound {G B} (W : Model G B) (tr : Coverage) {Q : Box} {gs : List (List ℕ)}
    (ok : cover G B Q gs tr = true) (fit : Fits W.X Q)
    (assigned : ∀ g∈gs, ∃ s,∀v∈g,v∈W.X s) : False := by
  induction tr generalizing Q gs with
  | close tr => exact verify_sound W tr (by simpa only [cover] using ok) fit
  | next l r il ir =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [cover,Bool.and_eq_true] at ok
      obtain ⟨s,all⟩ := assigned g List.mem_cons_self
      have rest := fun h (hx : h∈gs) => assigned h (List.mem_cons_of_mem g hx)
      cases s
      · exact il ok.1 (selectGroup_sound W g all fit) rest
      · exact ir ok.2 (selectGroup_sound W g all fit) rest

theorem reject {G B} (W : Model G B) (tr : Coverage) {gs : List (List ℕ)} {pool : List ℕ}
    (ok : cover G B (emptyBox pool) gs tr = true) (listed : ∀s,W.X s ⊆ pool.toFinset)
    (assigned : ∀ g∈gs,∃ s,∀v∈g,v∈W.X s) : False :=
  cover_sound W tr ok (fun s => ⟨empty_subset _,listed s⟩) assigned

#print axioms reject
end JointSearch
