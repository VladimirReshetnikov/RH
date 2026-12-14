import IPRADerivations.Algebra.FiniteSeries.ActionSum
import IPRADerivations.Algebra.FiniteSeries.Rectangle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetPiece

/-! Read one normalized residue coordinate of a sum of finite tables.
The prefactor and fixed-order exponential weight may be applied to each
summand before taking the scalar sum modulo the coefficient modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAdd (sum_vector_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jetRead (q F R S H i l A : PTm n) :=
  entry (monicMul q F R S H (entry A i)) l
ipra_subst jetRead [subst_entry,subst_monicMul]

theorem jet_read_congr (q F R S H i l : PTm n) {A B : PTm n} (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] jetRead q F R S H i l A ≐ jetRead q F R S H i l B :=
  entry_congr (mul_pair_congr q F R S (.eqRefl H) (entry_congr e (.eqRefl i))) (.eqRefl l)

theorem jet_read_zero (q F R S N H i l : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] jetRead q F R S H i l (jetZero q F N) ≐ zero := by
  have e := (mul_pair_congr q F R S (.eqRefl H) (jet_zero_at q F N i hi)).eqTrans
    (empty_product q F R S H)
  exact (entry_congr e (.eqRefl l)).eqTrans
    (zero_coordinates_at _ _ _ (packed_zero_coordinates q F) hl)

theorem jet_read_add (q F R S N H i l A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i N) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] jetRead q F R S H i l (jetAdd q F N A B) ≐
      rem (jetRead q F R S H i l A + jetRead q F R S H i l B) q := by
  have e := (mul_pair_congr q F R S (.eqRefl H) (jet_add_at q F N A B i hi)).eqTrans
    (mul_add_vec _ _ _ _ _ _ _ hq)
  exact (entry_congr e (.eqRefl l)).eqTrans (sum_vector_at _ _ _ _ _ hl)

theorem jet_read_sum (f g : PTm 2) (q F R S N H i l L x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i N) (hl : Γ ⊢[PRAAx] lt l F)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      jetRead (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift H)
        (Syn.shift i) (Syn.shift l) (inst2 f (var 0) (Syn.shift x)) ≐
        rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift q))) :
    Γ ⊢[PRAAx] jetRead q F R S H i l (jetSum f q F N L x) ≐ rem (ap2 (sumF g) L y) q := by
  ipra_induct_upto L using [subst_jetRead,subst_jetSum,subst_ap2]
  · ipra_rw [sum_zero,rem_zero]
    exact (jet_read_congr _ _ _ _ _ _ _ (jet_sum_zero _ _ _ _ _)).eqTrans
      (jet_read_zero _ _ _ _ _ _ _ _ hi hl)
  · ipra_step [ih,hw] with [hq,hi,hl] using [subst_jetRead,subst_jetSum,subst_ap2]
    refine (jet_read_congr _ _ _ _ _ _ _ (jet_sum_succ _ _ _ _ _ _)).eqTrans
      ((jet_read_add _ _ _ _ _ _ _ _ _ _ hq hi hl).eqTrans ?_)
    have pos := Common.pos_of_one_le hq
    ipra_rw [sum_succ']
    exact rem_add_congr pos (rem_eq_of_eq_rem pos ih)
      (rem_eq_of_eq_rem pos (rows.allOpen.wk2.impE hw))

theorem jet_read_mul_sum (f g : PTm 2) (q F R S N H i l L x y W : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i N) (hl : Γ ⊢[PRAAx] lt l F)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      jetRead (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift H)
        (Syn.shift i) (Syn.shift l)
        (jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
          (Syn.shift W) (inst2 f (var 0) (Syn.shift x))) ≐
        rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift q))) :
    Γ ⊢[PRAAx] jetRead q F R S H i l (jetMul q F R S N W (jetSum f q F N L x)) ≐
      rem (ap2 (sumF g) L y) q := by
  refine (jet_read_congr _ _ _ _ _ _ _ (jet_mul_sum _ _ _ _ _ _ _ _ _ hq)).eqTrans ?_
  refine jet_read_sum _ _ _ _ _ _ _ _ _ _ _ _ _ hq hi hl ?_
  ipra_enter [hw] using [subst_jetRead,subst_leftData]
  exact (jet_read_congr _ _ _ _ _ _ _ (left_at _ _ _ _ _ _ _ _ _)).eqTrans
    (rows.allOpen.wk.impE hw)

theorem jet_read_mul_piece_sum (f g : PTm 2) (p k F R S N H i l L x y W X d t : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k)) (hi : Γ ⊢[PRAAx] lt i N) (hl : Γ ⊢[PRAAx] lt l F)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      jetRead (Syn.shift (pw p k)) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift H)
        (Syn.shift i) (Syn.shift l)
        (jetMul (Syn.shift (pw p k)) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
          (Syn.shift W) (jetPiece (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R)
            (Syn.shift S) (Syn.shift X) (Syn.shift d) (Syn.shift N) (Syn.shift t)
            (inst2 f (var 0) (Syn.shift x)))) ≐
        rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift (pw p k)))) :
    let q := pw p k
    Γ ⊢[PRAAx] jetRead q F R S H i l
      (jetMul q F R S N W (jetPiece p k F R S X d N t (jetSum f q F N L x))) ≐
      rem (ap2 (sumF g) L y) q := by
  simp only [Syn.shift,pw,subst_ap2] at rows
  unfold jetPiece
  refine (jet_read_congr _ _ _ _ _ _ _ (jet_mul_congr _ _ _ _ _ (.eqRefl W)
    (jet_action_sum _ _ _ _ _ _ _ _ _ _ hq))).eqTrans ?_
  refine jet_read_mul_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hi hl ?_
  ipra_enter [hw] using [subst_jetRead,subst_jetActionData,subst_jetMul,subst_weight,subst_monicPower,pw]
  exact (jet_read_congr _ _ _ _ _ _ _ (jet_mul_congr _ _ _ _ _ (.eqRefl _)
    (jet_action_at _ _ _ _ _ _ _ _ _ _))).eqTrans (rows.allOpen.wk.impE hw)

#print axioms subst_jetRead
#print axioms jet_read_congr
#print axioms jet_read_zero
#print axioms jet_read_add
#print axioms jet_read_sum
#print axioms jet_read_mul_sum
#print axioms jet_read_mul_piece_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
