import K19MiddleBits

/-! A ternary search certificate contains only one split bit per visited
state. The least undecided label is recovered from the state. -/
namespace K19Middle.Shape
open JointListKernel K19Middle.Bits

def pivot (I : Input) (x : BState) : Nat :=
  ((I.pool.find? (fun l=>
    ((x.allowed false ||| x.allowed true).testBit l.index) &&
    !(x.required false).contains l.value && !(x.required true).contains l.value)).map Label.value).getD 0

def terminal (I : Input) (t : Keys) (x : BState) : Bool :=
  let st := toState I x
  collision st false || collision st true || t.reject (measure I st)

theorem leaf_ok {I : Input} {t : Keys} {x : BState} (ok : terminal I t x=true) :
    ∃tr,check I t x tr=true := by
  simp only [terminal,Bool.or_eq_true] at ok
  rcases ok with (a|b)|c
  · exact ⟨.invalid false,a⟩
  · exact ⟨.invalid true,b⟩
  · exact ⟨.close,c⟩

def splitAt (wire : Array Nat) (pos : Nat) : Bool :=
  (wire[pos/128]?.getD 0).testBit (pos%128)

def walk (I : Input) (t : Keys) (wire : Array Nat) : Nat → Nat → BState → Bool × Nat
  | 0,pos,x => (terminal I t x,pos+1)
  | fuel+1,pos,x =>
    if splitAt wire pos then
      let p := pivot I x
      let a := walk I t wire fuel (pos+1) (absentB I x p)
      let b := walk I t wire fuel a.2 (selectB I x false p)
      let c := walk I t wire fuel b.2 (selectB I x true p)
      (a.1 && b.1 && c.1, c.2)
    else (terminal I t x,pos+1)

theorem sound (I : Input) (t : Keys) (wire : Array Nat) (fuel pos : Nat) (x : BState)
    (ok : (walk I t wire fuel pos x).1=true) :
    ∃tr,K19Middle.verify I t (toState I x) tr=true := by
  suffices ∃tr,check I t x tr=true by
    obtain ⟨tr,h⟩ := this
    exact ⟨tr,check_eq I t x tr ▸ h⟩
  induction fuel generalizing pos x with
  | zero => exact leaf_ok ok
  | succ fuel ih =>
    simp only [walk] at ok
    split at ok
    next =>
      obtain ⟨⟨a,b⟩,c⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
      obtain ⟨ta,ha⟩ := ih _ _ a
      obtain ⟨tb,hb⟩ := ih _ _ b
      obtain ⟨tc,hc⟩ := ih _ _ c
      exact ⟨.split (pivot I x) ta tb tc,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ha,hb⟩,hc⟩⟩
    next => exact leaf_ok ok

def fullMask (ls : List Label) : Nat :=
  ls.foldr (fun p m=>2^p.index ||| m) 0

theorem full_has {p : Label} {ls : List Label} (hp : p∈ls) :
    (fullMask ls).testBit p.index=true := by
  induction ls with
  | nil => simp at hp
  | cons h t ih =>
    change (2^h.index ||| fullMask t).testBit p.index=true
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true]
    rcases List.mem_cons.mp hp with rfl|mem
    · exact Or.inl (by simp)
    · exact Or.inr (ih mem)

def initial (I : Input) : BState := ⟨fun _=>[],fun _=>fullMask I.pool⟩
theorem initial_eq (I : Input) : toState I (initial I)=empty I.pool := by
  unfold toState initial empty poolOf
  congr
  funext s
  exact List.filter_eq_self.mpr (fun _ hp=>full_has hp)

abbrev Program := Nat → Nat × Array Nat

def coverPass (I : Input) (t : Keys) (program : Program) :
    List (List Nat) → Nat → BState → Bool
  | [],k,x => (walk I t (program k).2 (program k).1 0 x).1
  | g::gs,k,x =>
    coverPass I t program gs (2*k) (clusterB I false x g) &&
    coverPass I t program gs (2*k+1) (clusterB I true x g)

theorem cover_sound (I : Input) (t : Keys) (program : Program)
    (gs : List (List Nat)) (k : Nat) (x : BState)
    (ok : coverPass I t program gs k x=true) :
    ∃c,K19Middle.cover I t (toState I x) gs c=true := by
  induction gs generalizing k x with
  | nil =>
    obtain ⟨tr,h⟩ := sound I t _ _ _ _ ok
    exact ⟨.terminal tr,h⟩
  | cons g gs ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨l,hl⟩ := ih _ _ a
    obtain ⟨r,hr⟩ := ih _ _ b
    rw [cluster_eq] at hl hr
    exact ⟨.fork l r,Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩

#print axioms cover_sound
#print axioms sound
end K19Middle.Shape
