import Std

/-! Integer interval exclusion over a side's finite list of exterior candidates. -/
namespace K19LocalWindow

structure State where
  numerator : Nat
  denominator : Nat
  free : List Nat

structure Window where
  horizon : Nat
  scale : Nat
  lo : Nat
  hi : Nat
  capN : Nat
  capD : Nat

structure Candidate where
  value : Nat
  smooth : Nat

def start (small : List Nat) : State :=
  ⟨(small.map (·+1)).prod, small.prod,
    small.filter (fun q => small.all (fun p => (p+1)%q != 0))⟩

def add (s : State) (c : Candidate) : State :=
  ⟨s.numerator*(c.value+1), s.denominator*c.value,
    c.value :: s.free.filter (fun q => (c.value+1)%q != 0)⟩

def compatible (s : State) (c : Candidate) : Bool :=
  let consumed := s.free.filter (fun q => (c.value+1)%q == 0)
  c.smooth * consumed.prod == c.value+1

def outside (w : Window) (s : State) : Bool :=
  w.hi*s.denominator ≤ s.numerator*w.scale ||
    s.numerator*w.capN*w.scale*(w.horizon+1)^s.free.length ≤
    w.lo*s.denominator*w.capD*(w.horizon-1)^s.free.length

def reject (w : Window) : List Candidate → State → Bool
  | [], s => outside w s
  | c::cs, s => reject w cs s && (!compatible s c || reject w cs (add s c))

inductive Reach : List Candidate → State → State → Prop where
  | done (s) : Reach [] s s
  | skip {c cs s t} : Reach cs s t → Reach (c::cs) s t
  | take {c cs s t} : compatible s c = true → Reach cs (add s c) t → Reach (c::cs) s t

theorem endpoint {w cs s t} (path : Reach cs s t) (ok : reject w cs s = true) :
    outside w t = true := by
  induction path with
  | done => exact ok
  | skip _ ih => exact ih (Bool.and_eq_true_iff.mp ok).1
  | take agree _ ih =>
    have h := (Bool.and_eq_true_iff.mp ok).2
    exact ih (by simpa [agree] using h)

#print axioms endpoint
end K19LocalWindow
