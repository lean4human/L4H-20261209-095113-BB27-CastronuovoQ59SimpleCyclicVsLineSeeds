import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic

/-!
Definitions adapted from TrureTuring (Apache-2.0), revision
837f9c718ae0607cf45876459311ba4677717d22, CastronuovoSeeds.lean.
They follow arXiv:2610.34096v1, §§2.2–2.5.
-/

abbrev CastronuovoQuestion59.Inputs (k : ℕ) := Fin k → Bool
abbrev CastronuovoQuestion59.Letter (k : ℕ) := Inputs k → Bool
abbrev CastronuovoQuestion59.LocalRule (n : ℕ) := (Fin n → Bool) → Bool

def CastronuovoQuestion59.constantLetter {k : ℕ} (b : Bool) : Letter k := fun _ => b

def CastronuovoQuestion59.projection {k : ℕ} (j : Fin k) : Letter k := fun u => u j

/-- The first offset is `-((n - 1) / 2)` and the last is `n / 2` for positive arity. -/
def CastronuovoQuestion59.offset {n : ℕ} (j : Fin n) : ℤ :=
  (j.val : ℤ) - ((n - 1) / 2 : ℕ)

def CastronuovoQuestion59.lineMove (i δ : ℤ) : ℤ := i + δ

def CastronuovoQuestion59.ringMove {N : ℕ} (i : ZMod N) (δ : ℤ) : ZMod N :=
  i + (δ : ZMod N)

/-- Apply the local rule at each site and each Boolean input assignment. -/
def CastronuovoQuestion59.liftStep {S : Type} {n k : ℕ} (φ : LocalRule n)
    (move : S → ℤ → S) (P : S → Letter k) (i : S) (u : Inputs k) : Bool :=
  φ (fun j => P (move i (offset j)) u)

abbrev CastronuovoQuestion59.lineStep {n k : ℕ} (φ : LocalRule n) :=
  liftStep (k := k) φ lineMove

abbrev CastronuovoQuestion59.ringStep {N n k : ℕ} (φ : LocalRule n) :=
  liftStep (k := k) φ (ringMove (N := N))

def CastronuovoQuestion59.orbit {C : Type} (F : C → C) : ℕ → C → C
  | 0, P => P
  | t + 1, P => F (orbit F t P)

def CastronuovoQuestion59.InSeedAlphabet {k : ℕ} (f : Letter k) : Prop :=
  f = constantLetter false ∨ f = constantLetter true ∨ ∃ j : Fin k, f = projection j

def CastronuovoQuestion59.SeedAlphabet {S : Type} {k : ℕ} (P : S → Letter k) : Prop :=
  ∀ i, InSeedAlphabet (P i)

def CastronuovoQuestion59.FiniteBackground {k : ℕ} (γ : Bool) (P : ℤ → Letter k) : Prop :=
  {i | P i ≠ constantLetter γ}.Finite

def CastronuovoQuestion59.LineSeed {k : ℕ} (P : ℤ → Letter k) : Prop :=
  SeedAlphabet P ∧ ∃ γ : Bool, FiniteBackground γ P

def CastronuovoQuestion59.CyclicSeed {N k : ℕ} (n : ℕ) (P : ZMod N → Letter k) : Prop :=
  n ≤ N ∧ SeedAlphabet P

def CastronuovoQuestion59.Simple {S : Type} {k : ℕ} (P : S → Letter k) : Prop :=
  ∀ j : Fin k, ∃! i : S, P i = projection j

/-- Realization includes time zero and compares entire Boolean functions. -/
def CastronuovoQuestion59.Realized {S : Type} {k : ℕ}
    (F : (S → Letter k) → (S → Letter k)) (P : S → Letter k) : Set (Letter k) :=
  {f | ∃ i : S, ∃ t : ℕ, orbit F t P i = f}

def CastronuovoQuestion59.Complete {S : Type} {k : ℕ}
    (F : (S → Letter k) → (S → Letter k)) (P : S → Letter k) : Prop :=
  Realized F P = Set.univ

def CastronuovoQuestion59.StronglyUniversal {n : ℕ} (φ : LocalRule n) (k : ℕ) : Prop :=
  ∃ P : ℤ → Letter k, LineSeed P ∧ Simple P ∧ Complete (lineStep φ) P

def CastronuovoQuestion59.StronglyCyclicUniversal {n : ℕ}
    (φ : LocalRule n) (k : ℕ) : Prop :=
  ∃ (N : ℕ) (P : ZMod N → Letter k), CyclicSeed n P ∧ Simple P ∧ Complete (ringStep φ) P

/-- Castronuovo–Dennunzio–Margara, arXiv:2610.34096v1, §5, p. 24, Question 5.9. -/
def wishpool_target_prop : Prop :=
  ∃ (n : ℕ) (φ : CastronuovoQuestion59.LocalRule n) (k : ℕ),
    0 < n ∧ 0 < k ∧ CastronuovoQuestion59.StronglyCyclicUniversal φ k ∧
      ¬ CastronuovoQuestion59.StronglyUniversal φ k
