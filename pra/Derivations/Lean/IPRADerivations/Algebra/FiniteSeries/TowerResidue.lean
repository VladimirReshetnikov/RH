import IPRADerivations.Algebra.FiniteSeries.BinomialMap
import IPRADerivations.Algebra.FiniteSeries.JetMap
import IPRADerivations.Algebra.FiniteSeries.TowerProduct

/-! # Projection of tower representatives to truncated residue series

Read only the first I rows, reducing each by a coefficient homomorphism.
The upper half of a product returns with multiplier pU. Moving p onto
the whole product lets us discard the carry even when U is unreduced. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def towerResidue (f : PTm 2) (I x A : PTm n) := jetMap f I x A
ipra_subst towerResidue [subst_jetMap]

theorem tower_residue_at (f : PTm 2) (I x A j : PTm n) (hj : Γ ⊢[PRAAx] lt j I) :
    Γ ⊢[PRAAx] entry (towerResidue f I x A) j ≐ inst2 f (entry A j) x :=
  jet_map_at _ _ _ _ _ hj

theorem tower_residue_prefix (f : PTm 2) (I x A B : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift I) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] towerResidue f I x A ≐ towerResidue f I x B := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_towerResidue]
  exact (tower_residue_at _ _ _ _ _ hj).eqTrans ((congrInst2 f (rows.allOpen.wk.impE hj) (.eqRefl _)).eqTrans
    (tower_residue_at _ _ _ _ _ hj).eqSymm)

variable [Coefficients]

theorem tower_residue_add (f : PTm 2) (q F R S p J r s x D I A B : PTm n)
    (hI : Γ ⊢[PRAAx] le I D) (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r s x) :
    Γ ⊢[PRAAx] towerResidue f I x (jetAdd q F D A B) ≐
      jetAdd p J I (towerResidue f I x A) (towerResidue f I x B) := by
  refine Prf.eqTrans (tower_residue_prefix f I x _ (jetAdd q F I A B) ?_)
    (jet_map_add _ _ _ _ _ _ _ _ _ _ _ _ _ hom)
  ipra_enter [hj] with [hI] using [subst_jetAdd]
  exact (jet_add_at _ _ _ _ _ _ (lt_of_lt_of_le hj hI)).eqTrans (jet_add_at _ _ _ _ _ _ hj).eqSymm

theorem tower_residue_jet_mul (f : PTm 2) (q F R S p J r s x D I A B : PTm n)
    (hI : Γ ⊢[PRAAx] le I D) (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r s x) :
    Γ ⊢[PRAAx] towerResidue f I x (jetMul q F R S D A B) ≐
      jetMul p J r s I (towerResidue f I x A) (towerResidue f I x B) := by
  refine Prf.eqTrans (tower_residue_prefix f I x _ (jetMul q F R S I A B) ?_)
    (jet_map_mul _ _ _ _ _ _ _ _ _ _ _ _ _ hom)
  ipra_enter [hj] with [hI] using [subst_jetMul]
  exact (jet_mul_at _ _ _ _ _ _ _ _ (lt_of_lt_of_le hj hI)).eqTrans (jet_mul_at _ _ _ _ _ _ _ _ hj).eqSymm

theorem tower_residue_cut (f : PTm 2) (q F x D I A : PTm n) (hI : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] towerResidue f I x (cutAbove q F (D+D) A D) ≐ towerResidue f I x A := by
  refine tower_residue_prefix _ _ _ _ _ ?_
  ipra_enter [hj] with [hI] using [subst_cutAbove]
  have live := lt_of_lt_of_le hj hI
  exact cut_above_keep _ _ _ _ _ _ (lt_of_lt_of_le live (le_add_right _ _)) live

theorem tower_residue_convolution (f : PTm 2) (q F R S p J r s x D I A B : PTm n)
    (hI : Γ ⊢[PRAAx] le I D) (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r s x) :
    Γ ⊢[PRAAx] towerResidue f I x (towerConvolution q F R S D A B) ≐
      jetMul p J r s I (towerResidue f I x A) (towerResidue f I x B) :=
  (tower_residue_jet_mul _ _ _ _ _ _ _ _ _ _ _ _ _ _ (le_trans hI (le_add_right D D)) hom).eqTrans
    (jet_mul_congr _ _ _ _ _ (tower_residue_cut _ _ _ _ _ _ _ hI) (tower_residue_cut _ _ _ _ _ _ _ hI))

theorem tower_residue_mul_of_carry (f : PTm 2) (q F R S p J r s x D I U A B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hI : Γ ⊢[PRAAx] le I D)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r s x)
    (carry : Γ ⊢[PRAAx] towerResidue f I x (jetAct q F R S D (coeffScale q F p U)
      (towerUpper D (towerConvolution q F R S D A B))) ≐ jetZero p J I) :
    Γ ⊢[PRAAx] towerResidue f I x (towerMul q F R S p D U A B) ≐
      jetMul p J r s I (towerResidue f I x A) (towerResidue f I x B) := by
  refine (tower_residue_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI hom).eqTrans ?_
  refine (jet_add_congr _ _ _ (tower_residue_convolution _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI hom) carry).eqTrans ?_
  exact (jet_add_comm _ _ _ _ _).eqTrans (jet_zero_add_mul _ _ _ _ _ _ _ hp)

theorem tower_residue_mul_of_zero (f : PTm 2) (q F R S p J r s x D I U A B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hI : Γ ⊢[PRAAx] le I D)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r s x)
    (zeroCarry : Γ ⊢[PRAAx] inst2 f (coeffScale q F p U) x ≐ coeffZero p J) :
    Γ ⊢[PRAAx] towerResidue f I x (towerMul q F R S p D U A B) ≐
      jetMul p J r s I (towerResidue f I x A) (towerResidue f I x B) := by
  refine tower_residue_mul_of_carry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hI hom ?_
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hj] with [hI,hom,zeroCarry] using [subst_towerResidue,subst_jetAct,subst_jetZero,
    subst_inst2,subst_coeffZero,subst_coeffScale,subst_coeffHom,subst_towerUpper,subst_towerConvolution]
  refine (tower_residue_at _ _ _ _ _ hj).eqTrans (Prf.eqTrans ?_ (jet_zero_at _ _ _ _ hj).eqSymm)
  refine (congrInst2 f (jet_act_at _ _ _ _ _ _ _ _ (lt_of_lt_of_le hj hI)) (.eqRefl _)).eqTrans ?_
  exact (coeff_map_mul _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    ((mul_pair_congr _ _ _ _ zeroCarry (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _))

variable [ModularCoefficients]

theorem tower_residue_carry (f : PTm 2) (q F R S p J r s x D I U C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (hI : Γ ⊢[PRAAx] le I D)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r s x) :
    Γ ⊢[PRAAx] towerResidue f I x (jetAct q F R S D (coeffScale q F p U) C) ≐ jetZero p J I := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hj] with [hq,hp,hI,hom] using
    [subst_towerResidue,subst_jetAct,subst_jetZero,subst_coeffScale,subst_coeffHom]
  refine (tower_residue_at _ _ _ _ _ hj).eqTrans (Prf.eqTrans ?_ (jet_zero_at _ _ _ _ hj).eqSymm)
  refine (congrInst2 f (jet_act_at _ _ _ _ _ _ _ _ (lt_of_lt_of_le hj hI)) (.eqRefl _)).eqTrans ?_
  refine (congrInst2 f (coeff_scalar_left _ _ _ _ _ _ _ hq) (.eqRefl _)).eqTrans ?_
  exact (coeff_map_scaled_product _ _ _ _ _ _ _ _ _ _ _ _ _ hq hp hom).eqTrans
    (ModularCoefficients.coeff_scale_dvd _ _ _ _ hp (dvd_self' (Common.pos_of_one_le hp)))

theorem tower_residue_mul (f : PTm 2) (q F R S p J r s x D I U A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (hI : Γ ⊢[PRAAx] le I D)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r s x) :
    Γ ⊢[PRAAx] towerResidue f I x (towerMul q F R S p D U A B) ≐
      jetMul p J r s I (towerResidue f I x A) (towerResidue f I x B) :=
  tower_residue_mul_of_carry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hI hom
    (tower_residue_carry _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hp hI hom)

#print axioms tower_residue_at
#print axioms tower_residue_prefix
#print axioms tower_residue_add
#print axioms tower_residue_jet_mul
#print axioms tower_residue_cut
#print axioms tower_residue_convolution
#print axioms tower_residue_mul_of_carry
#print axioms tower_residue_mul_of_zero
#print axioms tower_residue_carry
#print axioms tower_residue_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
