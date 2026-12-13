import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCopies

/-! The repeated chart realizes the tiled trace matrix for any positive number of copies. Mixed entries vanish before residue reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 285000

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

open SpreadNeighborTraceFamily (Family)
open SpreadNeighborCyclotomic (conductorLattice form subst_form powerBasis subst_powerBasis)
open SpreadNeighborKronecker (kron subst_kron)
variable (Y : Family) (Q : PTm 1)

open SpreadNeighborRepeatedTrace (tiles tile subst_tiles subst_tile)
open SpreadNeighborIntegralBasis (subst_shape)

theorem copies_gram (j f : PTm n) (u : Γ ⊢[PRAAx] inst1 B.size y ≐ m)
    (hi : Γ ⊢[PRAAx] lt (quo i m) (succ r)) :
    Γ ⊢[PRAAx] inst2 (gram (repeated R B)) i (data r f j y) ≐
      eqb (quo i m) (quo j m) * inst2 (gram B) (rem i m) (data zero f (rem j m) y) := by
  unfold gram data
  ipra_rw [contract_at,contract_at]
  ipra_sum_lin on f [_hl] with [u,hi] using [subst_inst1]
  ipra_rw [summand_at,summand_at,SpreadNeighborTraceTable.block_at,SpreadNeighborTraceTable.block_at]
  simp only [repeated]
  ipra_rw [copies_sum B.size B.first B.second _ u hi _,copies_sum B.size B.second B.first _ u hi _]
  ipra_ring

private theorem by_tile (a b c z : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] holds c D z) :
    Γ ⊢[PRAAx] holds (sel (eqb a b) c qzero) D (eqb a b*z) := by
  ipra_rcases eq_or_ne a b as v | v with [hd,h]
  · ipra_rw [sel_one (eqb_of_eq v),eqb_of_eq v,one_mul] using [subst_holds]
    exact h
  · ipra_rw [sel_zero (eqb_of_ne v),eqb_of_ne v,zero_mul] using [subst_holds]
    exact null hd

theorem tiled (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D)
    (s : Γ ⊢[PRAAx] shape B m D y)
    (h : Γ ⊢[PRAAx] agrees B T m D zero f y)
    (u : Γ ⊢[PRAAx] inst1 R y ≐ N) (e : Γ ⊢[PRAAx] N ≐ m*succ r) :
    Γ ⊢[PRAAx] shape (repeated R B) N D y ⋏
      agrees (repeated R B) (tiles T m N) N D r f y := by
  refine .andI (.andI u s.andE₂) ?_
  unfold agrees row
  ipra_enter [hj,hi] with [hm,hd,s,h,e] using [subst_shape,subst_agrees,subst_holds,subst_tiles,subst_cell,subst_data]
  have d := Common.pos_of_one_le hm
  have b := Division.quo_lt_of_lt_mul d (lt_congr (.eqRefl _) e hi)
  ipra_rw [SpreadNeighborRepeatedTrace.read _ _ hi hj,copies_gram R B _ _ s.andE₁ b] using [subst_holds]
  unfold tile
  exact by_tile _ _ _ _ hd (basis_pair h (div_mod_at d).andE₂ (div_mod_at d).andE₂)

#print axioms tiled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
