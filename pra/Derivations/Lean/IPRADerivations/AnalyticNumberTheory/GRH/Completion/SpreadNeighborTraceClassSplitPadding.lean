import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitAdjoin

/-! Entrywise residue tests for the stored scaled direct sum. Recover the previous representative by dividing by its clearing scalar, and leave the last block unscaled. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open Totient (phi)
open SpreadNeighborLinear (contract contract_at summand summand_at)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborIntegralBasis (Basis shape data subst_data)
open SpreadNeighborTraceTable (gram address subst_address)
open SpreadNeighborTraceProducts (agrees row subst_agrees)
open SpreadNeighborIntegralResidue (holds subst_holds)

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadNeighborPadding (flag_off)
variable (R M : PTm 1) (B C : Basis) (U V W Z : PTm 2)
variable {r a b m f t : PTm n}

open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero)
open GaussianTranslatedNonconstant (recode recode_eq recode_canonical)
open SourceCoefficientReductionSignedScalar (signed signed_zero subst_signed)
open SpreadNeighborAssembledForm (append subst_append)
open SpreadNeighborDiscriminantMatrix (scale scales scale_at subst_scale)
open SpreadNeighborClearing (reciprocal)
open SpreadNeighborReciprocalScale (cell_recovered subst_reciprocal)
open SpreadNeighborTraceProducts (basis_pair)
variable {D T L K N c : PTm n}

def enlarged (T K c m N : PTm n) :=
  append (scale (signed c zero) T m) K (reciprocal c) m N
ipra_subst enlarged [subst_append,subst_scale,subst_signed,subst_reciprocal]

theorem recoded (h : Γ ⊢[PRAAx] holds x D r) : Γ ⊢[PRAAx] holds (recode x) D r := by
  unfold holds SpreadNeighborIntegral.integer SpreadNeighborScalar.residue SpreadNeighborScalar.plus
    SpreadNeighborScalar.minus
  dsimp only
  ipra_rw [recode_eq _ (recode_canonical _)] using [subst_signed]
  exact h

theorem null (hd : Γ ⊢[PRAAx] le one D) : Γ ⊢[PRAAx] holds qzero D zero := by
  apply reads hd (a := zero) (b := zero)
  ipra_rw [mul_zero,add_zero] using [subst_signed]
  exact signed_zero.eqSymm

theorem recovered (hc : Γ ⊢[PRAAx] le one c) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hm : Γ ⊢[PRAAx] le m N) (K T : PTm n) :
    Γ ⊢[PRAAx] cell (enlarged T K c m N) i j ≐ recode (cell T i j) := by
  unfold enlarged
  refine (SpreadNeighborAssembledForm.read _ _ _ _ (le_trans hi hm) (le_trans hj hm)).eqTrans ?_
  refine (sel_one (eqb_of_eq hi)).eqTrans ((sel_one (eqb_of_eq hj)).eqTrans ?_)
  exact (scale_at _ _ hi hj).eqSymm.eqTrans (cell_recovered (scales _ _ _) hc hi hj)

private theorem within (hN : Γ ⊢[PRAAx] N ≐ m+L)
    (hi : Γ ⊢[PRAAx] lt i N) (bi : Γ ⊢[PRAAx] le m i) :
    Γ ⊢[PRAAx] lt (monus i m) L := by ipra_le! with [hi,hN,eq_add_of_le bi]

theorem extension_entry (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one D)
    (hN : Γ ⊢[PRAAx] N ≐ m+L) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] agrees B T m D r f y) (g : Γ ⊢[PRAAx] agrees C K L D zero f y) :
    Γ ⊢[PRAAx] holds (cell (enlarged T K c m N) i j) D
      (front m j*front m i*inst2 (gram B) i (data r f j y) +
       tail m j*tail m i*inst2 (gram C) (monus i m) (data zero f (monus j m) y)) := by
  have hm := le_congr (.eqRefl _) hN.eqSymm (le_add_right m L)
  have blocks := SpreadNeighborAssembledForm.blocks (scale (signed c zero) T m) K (reciprocal c) hm
  unfold tail front
  ipra_cases (lt_or_le i m) as [ai,bi] with [hi,hj,h,g,hc,hd,hm,blocks,hN]
  · ipra_cases (lt_or_le j m) as [aj,bj] with [ai,h,hc,hd,hm,blocks,hj]
    · ipra_rw* [eqb_of_eq aj,eqb_of_eq ai,monus_self,one_mul,zero_mul,add_zero,
        recovered hc ai aj hm K T] using [subst_holds]
      exact recoded (basis_pair h aj ai)
    · have z := (SpreadNeighborPadding.mixed_at blocks ai hj bj).andE₁
      unfold enlarged
      ipra_rw* [z,flag_off bj,eqb_of_eq ai,monus_self,mul_zero,zero_mul,zero_add] using [subst_holds]
      exact null hd
  ipra_cases (lt_or_le j m) as [aj,bj] with [bi,g,hd,hi,hj,hN,blocks]
  · have z := (SpreadNeighborPadding.mixed_at blocks aj hi bi).andE₂
    unfold enlarged
    ipra_rw* [z,flag_off bi,eqb_of_eq aj,monus_self,mul_zero,zero_mul,zero_add] using [subst_holds]
    exact null hd
  have ii := within hN hi bi
  have jj := within hN hj bj
  unfold enlarged
  ipra_rw* [SpreadNeighborAssembledForm.last (scale (signed c zero) T m) K (reciprocal c) hi hj bi bj,flag_off bi,flag_off bj,
    monus_zero,one_mul,zero_mul,zero_add] using [subst_holds]
  exact recoded (basis_pair g jj ii)

#print axioms extension_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
