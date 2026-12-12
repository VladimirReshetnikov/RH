import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborModularDimension

/-! Choose the distinguished vector to be the first basis vector
of the one-summand reference lattice. A unit-first basis of the
coefficient ring gives the norm-one vector in this convention.
The norm p² target is p² times each reference diagonal entry.
The ambient charts carry an additional p² on every trace form,
so the stored targets carry that same factor. -/

set_option autoImplicit false
set_option maxHeartbeats 80000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceFamily.Family

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul qmul_canonical canonical)
open GaussianTranslatedNonconstant (recode_eq)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_canonical)
open SpreadNeighborBox (target)
open SpreadNeighborIntegral (integer)
open SpreadNeighborNumerator (integer_of_signed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def diagonal (Z : Family) (j x : PTm n) := cell (inst2 Z.reference j x) zero zero

def normAt (Z : Family) (j y : PTm n) :=
  qmul (signed (Z.price y) zero) (Z.diagonal j (sndT y))

def normTargets (Z : Family) : PTm 2 :=
  Z.normAt (var 0) (sndT (var 1))

def storedTargets (Z : Family) : PTm 2 :=
  let y := sndT (var 1)
  qmul (signed (Z.price y) zero) (Z.normAt (var 0) y)

ipra_subst diagonal [subst_cell]
ipra_subst normAt [subst_qmul,subst_signed,subst_price,subst_diagonal]

theorem norm_at (Z : Family) (j t y : PTm n) :
    Γ ⊢[PRAAx] inst2 Z.normTargets j (pairT t y) ≐ Z.normAt j y := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT t y] Z.normTargets ≐ _
  simp only [normTargets,subst_normAt,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [snd_pair] using [subst_normAt]

theorem stored_at (Z : Family) (j t y : PTm n) :
    Γ ⊢[PRAAx] inst2 Z.storedTargets j (pairT t y) ≐
      qmul (signed (Z.price y) zero) (Z.normAt j y) := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT t y] Z.storedTargets ≐ _
  simp only [storedTargets,subst_qmul,subst_signed,subst_price,subst_normAt,subst_sndT,
    PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [snd_pair] using [subst_qmul,subst_signed,subst_price,subst_normAt]

theorem norm_canonical (Z : Family) (j y : PTm n) : Γ ⊢[PRAAx] canonical (Z.normAt j y) :=
  qmul_canonical _ _

theorem norm_target (Z : Family) (j y : PTm n) (h : Γ ⊢[PRAAx] integer (Z.diagonal j (sndT y))) :
    Γ ⊢[PRAAx] target (Z.normAt j y) := by
  have e := integer_of_signed (Γ := Γ) (recode_eq _ (signed_canonical (Z.price y) zero))
  exact (recode_eq _ (Z.norm_canonical j y)).eqSymm.eqTrans
    (SpreadNeighborIntegralProduct.multiply e h)

theorem norm_square (Z : Family) (i j x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 Z.split (pairT i x))) :
    let p := inst1 Z.split (pairT i x)
    Γ ⊢[PRAAx] Z.normAt j (pairT (succ i) x) ≐ qmul (signed (p*p) zero) (Z.diagonal j x) := by
  intro p
  unfold normAt
  ipra_rw [Z.price_at i x hp,snd_pair] using [subst_qmul,subst_signed,subst_diagonal]

#print axioms norm_target
#print axioms norm_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceFamily.Family
