import Std

namespace K19Mandatory

abbrev scale : Nat := 18446744073709551616
abbrev width : Nat := 2000000

structure State where
  lo : Nat
  hi : Nat
deriving DecidableEq, Repr

def advance (v : State) : State :=
  let divisor := if v.lo*257 ≥ 512*scale then 512 else 256
  ⟨v.lo*257/divisor,v.hi*257/divisor+1⟩

def accept (n : Nat) : Bool := if n ≤ 21905508587719360513 then if n ≤ 19071055572197243016 then if n ≤ 18456461007854381182 then decide (18446744073439116160 ≤ n ∧ n ≤ 18456461007854381182) else decide (19061015066811886294 ≤ n ∧ n ≤ 19071055572197243016) else if n ≤ 21199569346117032917 then decide (21188408223485684403 ≤ n ∧ n ≤ 21199569346117032917) else decide (21893975803086039555 ≤ n ∧ n ≤ 21905508587719360513) else if n ≤ 32119672542813300865 then if n ≤ 31084565908120102967 then decide (31068200544924598844 ≤ n ∧ n ≤ 31084565908120102967) else decide (32102762217973474860 ≤ n ∧ n ≤ 32119672542813300865) else if n ≤ 35704537846296117761 then decide (35685740166055661149 ≤ n ∧ n ≤ 35704537846296117761) else decide (36874064510645732984 ≤ n ∧ n ≤ 36893488147955974145)

def regular (v : State) : Bool := scale < v.lo && v.hi < 2*scale && v.hi ≤ v.lo+width

def check : Nat → Nat → State → List Nat → State → Bool
  | 0,_,v,allowed,stop => allowed.isEmpty && v == stop
  | n+1,d,v,allowed,stop =>
    let w := advance v
    regular w && (if accept w.lo then
      match allowed with
      | [] => false
      | x::xs => x == d+1 && check n (d+1) w xs stop
    else check n (d+1) w allowed stop)

def iter : Nat → State → State
  | 0,v => v
  | n+1,v => iter n (advance v)

theorem check_sound {n d : Nat} {v stop : State} {ls : List Nat}
    (h : check n d v ls stop=true) :
    iter n v=stop ∧ ∀ j, 0<j → j≤n →
      regular (iter j v)=true ∧ (accept (iter j v).lo=true → d+j∈ls) := by
  induction n generalizing d v ls with
  | zero =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨h.2,by omega⟩
  | succ n ih =>
    simp only [check,Bool.and_eq_true] at h
    obtain ⟨reg,h⟩ := h
    by_cases pass : accept (advance v).lo=true
    · simp only [pass,if_true] at h
      cases ls with
      | nil => contradiction
      | cons x xs =>
        simp only [Bool.and_eq_true,beq_iff_eq] at h
        obtain ⟨rfl,h⟩ := h
        obtain ⟨endp,all⟩ := ih h
        refine ⟨endp,?_⟩
        intro j pos le
        cases j with
        | zero => omega
        | succ j =>
          cases j with
          | zero => exact ⟨reg,fun _ => List.mem_cons_self⟩
          | succ j =>
            obtain ⟨a,b⟩ := all (j+1) (by omega) (by omega)
            exact ⟨a,fun p=>List.mem_cons_of_mem _ (by simpa only [show d+1+(j+1)=d+(j+2) by omega] using b p)⟩
    · simp only [pass] at h
      obtain ⟨endp,all⟩ := ih h
      refine ⟨endp,?_⟩
      intro j pos le
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero => exact ⟨reg,fun p=>False.elim (pass p)⟩
        | succ j =>
          obtain ⟨a,b⟩ := all (j+1) (by omega) (by omega)
          exact ⟨a,fun p=>by simpa only [show d+1+(j+1)=d+(j+2) by omega] using b p⟩

end K19Mandatory
