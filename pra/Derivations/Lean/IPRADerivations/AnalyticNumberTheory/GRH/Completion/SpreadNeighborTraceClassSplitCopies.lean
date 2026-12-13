import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitAppended

/-! Place the rank-one chart in each of the consecutive blocks of a repeated ordinary trace form. Each column has one active copy. -/

set_option autoImplicit false
set_option maxHeartbeats 295000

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

def copied (m j k l y : PTm n) :=
  eqb (quo j m) k * inst2 U (rem j m) (pairT zero (pairT l y))

def copies : PTm 2 :=
  let z := sndT (var 1)
  copied U (inst1 M (sndT z)) (var 0) (fstT (var 1)) (fstT z) (sndT z)

def repeated : Basis :=
  ⟨R,B.modulus,copies B.size B.first,copies B.size B.second⟩

ipra_subst copied [subst_inst2]

theorem copies_at (j k l y : PTm n) (u : Γ ⊢[PRAAx] inst1 M y ≐ m) :
    Γ ⊢[PRAAx] inst2 (copies M U) j (pairT k (pairT l y)) ≐ copied U m j k l y := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT k (pairT l y)] (copies M U) ≐ _
  simp only [copies,subst_copied,subst_inst1,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair,u] using [subst_copied,subst_inst1]

private theorem meet (a b h : PTm n) :
    Γ ⊢[PRAAx] eqb a h * eqb b h ≐ eqb a h * eqb a b := by
  ipra_cases (eq_or_ne a h) as [e,d]
  · ipra_cases (eq_or_ne a b) as [u,v] with [e]
    · ipra_rw [eqb_of_eq (u.eqSymm.eqTrans e),eqb_of_eq u]
    · ipra_rw [e] at v
      ipra_rw [e,eqb_of_ne v,eqb_of_ne (Order.ne_symm v)]
  · ipra_rw* [eqb_of_ne d,zero_mul]

private theorem lock (a b h x y : PTm n) :
    Γ ⊢[PRAAx] eqb a h * x * (eqb b h * y) ≐ eqb a h * (eqb a b * (x*y)) := by
  refine .eqTrans ?_ ((congrMul (meet a b h) (.eqRefl (x*y))).eqTrans ?_) <;> ipra_ring

theorem copies_sum (l : PTm n) (u : Γ ⊢[PRAAx] inst1 M y ≐ m)
    (hi : Γ ⊢[PRAAx] lt (quo i m) (succ r)) (j : PTm n) :
    Γ ⊢[PRAAx] inst2 (contract (transpose (copies M U)) (copies M V)) i (address r l j y) ≐
      eqb (quo i m) (quo j m) * inst2 (contract (transpose U) V) (rem i m)
        (address zero l (rem j m) y) := by
  ipra_rw [single]
  unfold address
  refine (contract_at _ _ _ _ _ _).eqTrans ?_
  let w := eqb (quo i m) (quo j m) * (inst2 V (rem i m) (pairT zero (pairT l y)) *
    inst2 U (rem j m) (pairT zero (pairT l y)))
  have e := sum_delta (var 1) (x := w) hi
  have z : inst2 (var 1) (quo i m) w = w := by simp [inst2]
  rw [z] at e
  unfold w at e
  refine .eqTrans ?_ (e.eqTrans ?_)
  · apply sum_congr_bounded
    ipra_enter [_hk] with [u] using [subst_inst1,subst_inst2]
    rw [inst2_dB]
    ipra_rw [summand_at,transpose_at,copies_at M U _ _ _ _ u,copies_at M V _ _ _ _ u,
      fst_pair,snd_pair]
    unfold copied
    refine .eqTrans (mul_comm _ _) ?_
    exact lock _ _ _ _ _
  · exact congrMul (.eqRefl _) (mul_comm _ _)

#print axioms copies_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
