import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFactorialIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphDivisor
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalReaderGramFloor
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.AbsoluteComparison

/-! # Absolute product lower bound from the measured graph divisor

For a full column matrix X, the Gram determinant multiplied by the
square of the graph divisor is a positive integer. Equivalently, for
any nonzero volume v the absolute cross products for v / d² and
det(XᵀX) v are ordered by divisibility.
-/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (divide subst_divide)
open RationalFactorialIntegral (value_natCode)
open RationalFullRankSolver (fullColumns subst_fullColumns)
open RationalGraphColumns (divisor divisor_pos divisor_val subst_divisor)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value value_power value_multiply absCross absCross_dvd
  subst_nonzero subst_value)
open RationalPrimeValuationOrder (value_divide zle_congr)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalScalarPowerGaussianEmbedding (power subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p L r X v w : PTm n}

def indexQuotient (v d : PTm n) := divide v (power (natCode d) two)
ipra_subst indexQuotient [subst_divide,subst_power,subst_natCode]

theorem index_value (X L r : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hv : Γ ⊢[PRAAx] nonzero v) :
    let d := divisor X L r
    Γ ⊢[PRAAx] nonzero (indexQuotient v d) ⋏
      ZT.eq (value p (indexQuotient v d))
        (value p v - ZT.ofNat two * ZT.ofNat (clearCost p X L r)) := by
  intro d
  have vd := value_natCode p d hp (divisor_pos X L r)
  have vd' : Γ ⊢[PRAAx] ZT.eq (value p (natCode d)) (ZT.ofNat (clearCost p X L r)) := by
    apply ZT.derive
    rw [ZT.toZ_eq vd.andE₂]
    simp only [d,ZT.toZ_ofNat,Q.sound (divisor_val X L r hp)]
  have sq := value_power p _ two hp vd.andE₁
  have price := value_divide p v _ hp hv sq.andE₁
  refine .andI price.andE₁ (ZT.derive ?_)
  unfold indexQuotient
  simp only [ZT.toZ_eq price.andE₂,ZT.toZ_sub,ZT.toZ_eq sq.andE₂,ZT.toZ_mul,ZT.toZ_eq vd']

theorem index_dvd (hv : Γ ⊢[PRAAx] nonzero v) (hw : Γ ⊢[PRAAx] nonzero w)
    (test : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
      zle (value (var 0) (Syn.shift v) - ZT.ofNat two *
        ZT.ofNat (clearCost (var 0) (Syn.shift X) (Syn.shift L) (Syn.shift r)))
        (value (var 0) (Syn.shift w)))) :
    let a := indexQuotient v (divisor X L r)
    Γ ⊢[PRAAx] dvd (absCross a w) (absCross w a) := by
  intro a
  refine absCross_dvd (index_value X L r prime_two hv).andE₁ hw ?_
  ipra_enter [hp] with [hv] using [a,subst_indexQuotient,subst_divisor,subst_nonzero]
  exact zle_congr (index_value (Syn.shift X) (Syn.shift L) (Syn.shift r) hp hv).andE₂.eqSymm (ZT.derive rfl)
    (test.allOpen.wk.impE hp)

theorem measured_gram_floor (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] fullColumns X L r) :
    let q := determinant (matMul (transpose X L r) X r L r) r
    Γ ⊢[PRAAx] zle (ZT.ofNat zero)
      (value p q + ZT.ofNat two * ZT.ofNat (clearCost p X L r)) := by
  intro q
  have d := colClearMat_det_val p X L r hp
  have b := gram_floor_of_clear hp rank d.andE₁ (colClearMat_clears p X L r hp)
  refine zle_congr (ZT.derive rfl) (ZT.derive ?_) b
  simp only [q,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq d.andE₂]

theorem measured_product_dvd (rank : Γ ⊢[PRAAx] fullColumns X L r) (hv : Γ ⊢[PRAAx] nonzero v) :
    let q := determinant (matMul (transpose X L r) X r L r) r
    let a := indexQuotient v (divisor X L r)
    let b := multiply q v
    Γ ⊢[PRAAx] dvd (absCross a b) (absCross b a) := by
  intro q a b
  refine index_dvd (X := X) (L := L) (r := r) hv (value_multiply _ q v prime_two (gram_nonzero rank) hv).andE₁ ?_
  ipra_enter [hp] with [rank,hv] using [b,q,subst_multiply,subst_determinant,subst_matMul,
    subst_transpose,subst_fullColumns,subst_nonzero]
  have floor := measured_gram_floor hp rank
  have h := value_multiply _ _ _ hp (gram_nonzero rank) hv
  dsimp only at floor
  ipra_zle zsl floor with ZT.toZ_eq h.andE₂

#print axioms index_value
#print axioms index_dvd
#print axioms measured_gram_floor
#print axioms measured_product_dvd

end LeanProofs.IPRA.Analysis.RationalLocalClearing
