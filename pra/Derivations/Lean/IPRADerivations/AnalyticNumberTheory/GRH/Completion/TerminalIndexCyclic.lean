import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexImages

/-! The scalar unit generates the power basis. A preimage of a
nonzero multiple of that one vector therefore already certifies
full rank of a determinant action. -/

set_option autoImplicit false
set_option maxHeartbeats 125000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalSyntheticDivision (qone)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarOne embed embed_congr embed_multiply embed_one)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicSplitProduct (productRemainder)
open TerminalCrossScalar (rows)
open TerminalIndexedAction (action)
open TerminalIndexedColumn (first at_first restrict)
open TerminalIndexedCompanion (unit)
open TerminalIndexedMatrix (same lift mul compose trans symm refl)
open TerminalInverseColumn (regular represented read first_column)
open TerminalLocalConstant (constant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem reverse_first {A B m : PTm n} (h : Γ ⊢[PRAAx] first A B m) :
    Γ ⊢[PRAAx] first B A m := by
  unfold first TerminalIndexedColumn.equal
  ipra_enter [hi] with [h]
  exact (at_first h hi).eqSymm

theorem unscale_unit (A Y c d m : PTm n) (inv : Γ ⊢[PRAAx] multiply d c ≐ scalarOne)
    (hit : Γ ⊢[PRAAx] first (scaleMatrix c m) (mul A (lift Y m) m) m) :
    Γ ⊢[PRAAx] first (mul A (lift (dilate d Y m) m) m) (lift (unit m) m) m := by
  have e := (embed_multiply d c (Γ := Γ)).eqSymm.eqTrans ((embed_congr inv).eqTrans embed_one)
  have a := compose (refl A m) (dilate_lift d Y m (Γ := Γ))
  have b := commute_scale (Γ := Γ) A d (lift Y m) m
  have t := restrict (TerminalIndexedMatrix.trans a b)
  have j := TerminalIndexedColumn.compose (scaleMatrix d m) (reverse_first hit)
  have k := TerminalIndexedScale.combine (embed d) (embed c) qone m e
  have u := TerminalIndexedMatrix.trans k (symm (TerminalLatticeMap.unit_matrix m))
  exact TerminalIndexedColumn.join (TerminalIndexedColumn.join t j) (restrict u)

theorem extend_unit (F D Y m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (h : Γ ⊢[PRAAx] first (mul (action F D m) (lift Y m) m) (lift (unit m) m) m) :
    Γ ⊢[PRAAx] same (mul (action F D m) (action F (rows (read Y m) m) m) m)
      (lift (unit m) m) m := by
  let W := rows (read Y m) m
  have a := TerminalIndexedColumn.compose (action F D m) (first_column (Γ := Γ) F Y m)
  have b := TerminalIndexedColumn.join a h
  have e := TerminalIndexedAction.product F D W m hm len hf
  have t := TerminalIndexedColumn.join (restrict e) b
  have i := TerminalInverseUnit.identity F (productRemainder F D W m) m t
  have j := TerminalLatticeNeutral.constant_one F m hm
  have k := TerminalInverseUnit.identity F (constant scalarOne m) m (restrict j)
  have s := TerminalIndexedMatrix.trans (symm e) i
  have v := TerminalIndexedMatrix.trans (symm k) j
  exact TerminalIndexedMatrix.trans s v

theorem rank_of_unit (p F D Y m c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (hit : Γ ⊢[PRAAx] onUnit p (action F D m) Y m (RationalPrimeValuation.ratio p c zero)) :
    Γ ⊢[PRAAx] regular (multiplicationMatrix F D m) m := by
  let Z := dilate (RationalPrimeValuation.ratio p zero c) Y m
  let W := rows (read Z m) m
  have t := unscale_unit (action F D m) Y _ _ m (reciprocal p zero c hp) hit.andE₁
  have e := extend_unit F D Z m hm len hf t
  have a := compose (represented F D m hm hf hd) (refl (action F W m) m)
  have b := TerminalIndexedMatrix.trans a e
  have f := TerminalLocalMinor.rank p (unit m) m hp (TerminalStandardPower.basis p m hp).andE₁
  exact rank_factor (unit m) (multiplicationMatrix F D m) (action F W m) m (symm b) f

#print axioms unscale_unit
#print axioms extend_unit
#print axioms rank_of_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
