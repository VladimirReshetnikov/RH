import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameIntegrality

/-! # The same rational left factor works at every prime

The finite data consist of a frame and local representatives through
a cutoff. At larger primes the representative is the identity.
The rational isometry uses only the frames, independently of p. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalProjectedEnergy (equalGramData subst_equalGramData)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def globalFactor (L : PTm 2) (E a H U h D Y Z t u : PTm n) :=
  let r := fun z : PTm n => Syn.shift z
  let g := fun v => point L (var 0) (r D) (r U*r h) (r v)
  Fm.all (prime (var 0) ⟶ localFactor (r E) (r a) (r H) (var 0)
    (r U) (r h) (g t) (g u) (r Y) (r Z))

ipra_subst globalFactor [subst_prime,subst_localFactor,subst_point]

theorem global_factor_at {L : PTm 2} {E a H U h D Y Z t u p : PTm n}
    (f : Γ ⊢[PRAAx] globalFactor L E a H U h D Y Z t u) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] localFactor E a H p U h (point L p D (U*h) t) (point L p D (U*h) u) Y Z := by
  ipra_elim f at p with [hp] using [globalFactor,subst_prime,subst_localFactor,subst_point]

theorem global_factor_of_gram (Y V L : PTm 2) (E a C U h D x i j : PTm n)
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (l : Γ ⊢[PRAAx] regularGL E a U h (inst2 Y i x))
    (r : Γ ⊢[PRAAx] regularGL E a U h (inst2 Y j x))
    (fl : Γ ⊢[PRAAx] frameTests L E a (basisTraceGram E C h) (inst2 Y i x) U h D (pairT i x))
    (fr : Γ ⊢[PRAAx] frameTests L E a (basisTraceGram E C h) (inst2 Y j x) U h D (pairT j x))
    (vl : Γ ⊢[PRAAx] patched L V (inst2 Y i x) U h D (pairT i x))
    (vr : Γ ⊢[PRAAx] patched L V (inst2 Y j x) U h D (pairT j x))
    (eq : Γ ⊢[PRAAx] equalGramData Y V (basisTraceGram E C h) U h x i j) :
    Γ ⊢[PRAAx] globalFactor L E a (basisTraceGram E C h) U h D (inst2 Y i x) (inst2 Y j x)
      (pairT i x) (pairT j x) := by
  unfold globalFactor
  ipra_enter [hp] with [b,l,r,fl,fr,vl,vr,eq] using [subst_traceBasis,subst_regularGL,
    subst_frameTests,subst_patched,subst_equalGramData,subst_inst2,subst_pairT,subst_prime,
    subst_localFactor,subst_point,subst_basisTraceGram]
  have ng := frame_at_prime hp b fl
  have ng' := frame_at_prime hp b fr
  unfold traceBasis at b
  ipra_rcases b as ⟨hh,star,basis,_,unit,d⟩
  exact local_factor_of_gram Y V _ _ _ _ _ _ _ _ _ _ _ hp hh star.andE₁ basis unit
    d.andE₁ d.andE₂.andE₁ l r ng ng' (near_at_prime hp hh fl vl) (near_at_prime hp hh fr vr) eq

#print axioms subst_globalFactor
#print axioms global_factor_at
#print axioms global_factor_of_gram

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
