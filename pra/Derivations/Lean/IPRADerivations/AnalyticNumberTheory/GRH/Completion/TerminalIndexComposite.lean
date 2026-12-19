import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSlack

/-! Compose two local lattice inclusions. The exponents add and
the integral coordinate maps multiply in reverse order. No
commutativity, invertibility or primitivity of the basis is used. -/

set_option autoImplicit false
set_option maxHeartbeats 105000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalGaussianEmbedding (embed embed_congr embed_multiply)
open RationalMatrixProductDeterminant (product)
open RationalPrimeValuation (ratio subst_ratio)
open TerminalIndexedMatrix (same lift mul assoc compose trans refl symm lift_product)
open TerminalIndexedCompanion (unit integral_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_inside (p c B m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] inside p c (scaleMatrix c m) B (unit m) m :=
  .andI (integral_unit p m hp) (compose (refl _ _) (TerminalLatticeNeutral.right B m))

theorem inside_of_same {p c D E B U m : PTm n}
    (e : Γ ⊢[PRAAx] same D E m) (h : Γ ⊢[PRAAx] inside p c E B U m) :
    Γ ⊢[PRAAx] inside p c D B U m :=
  .andI h.andE₁ (trans (compose e (refl (mul (lift B m) (lift U m) m) m)) h.andE₂)

private theorem factor_right (p c E B V U m : PTm n)
    (h : Γ ⊢[PRAAx] inside p c E B V m) :
    Γ ⊢[PRAAx] same (mul E (mul (lift B m) (lift (product V U m) m) m) m)
      (mul (scaleMatrix c m) (mul (lift B m) (lift U m) m) m) m := by
  have a := compose (refl (lift B m) m) (lift_product (Γ := Γ) V U m)
  have j := trans a (symm (assoc (lift B m) (lift V m) (lift U m) m))
  have k := compose (refl E m) j
  have r := symm (assoc (Γ := Γ) E (mul (lift B m) (lift V m) m) (lift U m) m)
  have t := compose h.andE₂ (refl (lift U m) m)
  have z := assoc (Γ := Γ) (scaleMatrix c m) (lift B m) (lift U m) m
  exact trans (trans k r) (trans t z)

private theorem scales (p a b m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] same (mul (scaleMatrix (ratio p b zero) m) (scaleMatrix (ratio p a zero) m) m)
      (scaleMatrix (ratio p (a+b) zero) m) m := by
  have e := TerminalIndexedRatio.add p b zero a zero hp
  ipra_rw [add_comm b a,zero_add (zero : PTm n)] at e using [subst_ratio]
  exact TerminalIndexedScale.combine _ _ _ _ ((embed_multiply _ _).eqSymm.eqTrans (embed_congr e))

theorem compose_inside (p a b D E B U V m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (left : Γ ⊢[PRAAx] inside p (ratio p a zero) D B U m)
    (right : Γ ⊢[PRAAx] inside p (ratio p b zero) E B V m) :
    Γ ⊢[PRAAx] inside p (ratio p (a+b) zero) (mul D E m) B (product V U m) m := by
  refine .andI (TerminalIndexedLattice.compose p V U m hp right.andE₁ left.andE₁) ?_
  let q := ratio p b zero
  let X := mul (lift B m) (lift U m) m
  have i := assoc (Γ := Γ) D E (mul (lift B m) (lift (product V U m) m) m) m
  have j := compose (refl D m) (factor_right p q E B V U m right)
  have k := commute_scale (Γ := Γ) D q X m
  have s := compose (refl (scaleMatrix q m) m) left.andE₂
  have t := symm (assoc (Γ := Γ) (scaleMatrix q m) (scaleMatrix (ratio p a zero) m) (lift B m) m)
  have z := compose (scales p a b m hp) (refl (lift B m) m)
  have h := TerminalIndexedMatrix.trans i j
  have u := TerminalIndexedMatrix.trans k s
  have v := TerminalIndexedMatrix.trans t z
  exact TerminalIndexedMatrix.trans (TerminalIndexedMatrix.trans h u) v

#print axioms scalar_inside
#print axioms compose_inside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
