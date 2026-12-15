import IPRADerivations.Algebra.FiniteSeries.CoefficientMap
import IPRADerivations.Algebra.FiniteSeries.Constants
import IPRADerivations.Algebra.FiniteSeries.TableSums

/-! Entrywise transport of truncated series along a coefficient homomorphism.
Only coefficients below the common truncation order N are read. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jetMapBody (f : PTm 2) : PTm 2 :=
  inst2 f (entry (sndT (var 1)) (var 0)) (fstT (var 1))

theorem jet_map_body (f : PTm 2) (x A i : PTm n) :
    Γ ⊢[PRAAx] inst2 (jetMapBody f) i (pairT x A) ≐ inst2 f (entry A i) x := by
  ipra_eval [jetMapBody,subst_inst2,subst_entry]
  exact congrInst2 f (entry_congr (snd_pair x A) (.eqRefl i)) (fst_pair x A)

def jetMap (f : PTm 2) (N x A : PTm n) :=
  sequence (jetMapBody f) N (pairT x A)
ipra_subst jetMap [subst_sequence]

theorem jet_map_at (f : PTm 2) (N x A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetMap f N x A) i ≐ inst2 f (entry A i) x :=
  (sequence_decode (jetMapBody f) hi).eqTrans (jet_map_body f x A i)

/-- The identity reads a table of the same length back exactly. -/
theorem jet_map_identity_sequence (f : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] jetMap (var 0) N x (sequence f N y) ≐ sequence f N y := by
  apply sequence_congr_bounded (jetMapBody (var 0)) f
  ipra_enter [hi] using [subst_sequence,subst_pairT]
  exact (jet_map_body (var 0) _ _ _).eqTrans (sequence_decode f hi)

theorem jet_map_congr (f : PTm 2) (N x : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] jetMap f N x A ≐ jetMap f N x B := by
  ipra_rw [h] using [subst_jetMap]

variable [Coefficients]

theorem jet_map_zero (f : PTm 2) (Q D R S p I r s x N : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap f N x (jetZero Q D N) ≐ jetZero p I N := by
  refine sequence_congr_bounded (jetMapBody f) (var 1) _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_coeffHom,subst_jetZero,subst_coeffZero]
  refine (jet_map_body f _ _ _).eqTrans ?_
  exact (congrInst2 f (jet_zero_at _ _ _ _ hi) (.eqRefl _)).eqTrans h.andE₁

private theorem map_constant_body (f : PTm 2) (Q D p I x A i : PTm n)
    (hz : Γ ⊢[PRAAx] inst2 f (coeffZero Q D) x ≐ coeffZero p I) :
    Γ ⊢[PRAAx] inst2 f (inst2 constantBody i (constantData Q D A)) x ≐
      inst2 constantBody i (constantData p I (inst2 f A x)) := by
  ipra_cases (zero_or_succ i) as [z,k] with [hz]
  · ipra_rw [z,constant_zero,constant_zero] using [subst_inst2]
  · ipra_rw [k,constant_succ,constant_succ] using [subst_inst2]
    exact hz

theorem jet_map_const (f : PTm 2) (Q D R S p I r s x N A : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap f N x (jetConst Q D N A) ≐ jetConst p I N (inst2 f A x) := by
  refine sequence_congr_bounded (jetMapBody f) constantBody _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_coeffHom,subst_jetConst,subst_constantData,subst_inst2]
  refine (jet_map_body f _ _ _).eqTrans ?_
  exact (congrInst2 f (sequence_decode constantBody hi) (.eqRefl _)).eqTrans
    (map_constant_body f _ _ _ _ _ _ _ h.andE₁)

theorem jet_map_unit (f : PTm 2) (Q D R S p I r s x N : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap f N x (jetUnit Q D R S N) ≐ jetUnit p I r s N := by
  unfold jetUnit
  refine (jet_map_const f _ _ _ _ _ _ _ _ _ _ _ h).eqTrans ?_
  ipra_rw [h.andE₂.andE₁] using [subst_jetConst]

theorem jet_map_add (f : PTm 2) (Q D R S p I r s x N A B : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap f N x (jetAdd Q D N A B) ≐
      jetAdd p I N (jetMap f N x A) (jetMap f N x B) := by
  refine sequence_congr_bounded (jetMapBody f) jetAddBody _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_coeffHom,subst_jetAdd,subst_jetAddData,subst_jetMap]
  refine (jet_map_body f _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  refine (congrInst2 f (jet_add_at _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  exact (coeff_map_add f _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
    (sum_congr _ _ (jet_map_at f _ _ _ _ hi).eqSymm (jet_map_at f _ _ _ _ hi).eqSymm)

omit [Coefficients] in
private theorem map_entry (f : PTm 2) (N x A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 f (inst2 jetEntry i A) x ≐ inst2 jetEntry i (jetMap f N x A) :=
  (congrInst2 f (jet_entry _ _) (.eqRefl _)).eqTrans
    ((jet_map_at f N x A i hi).eqSymm.eqTrans (jet_entry _ _).eqSymm)

theorem jet_map_mul (f : PTm 2) (Q D R S p I r s x N A B : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap f N x (jetMul Q D R S N A B) ≐
      jetMul p I r s N (jetMap f N x A) (jetMap f N x B) := by
  refine sequence_congr_bounded (jetMapBody f) (productBody jetEntry jetEntry) _ _ _ ?_
  ipra_enter [hm] with [h] using [subst_coeffHom,subst_jetMul,subst_productData,subst_jetMap]
  refine (jet_map_body f _ _ _).eqTrans (Prf.eqTrans ?_ (product_at _ _ _ _ _ _ _ _ _).eqSymm)
  refine (congrInst2 f (jet_mul_at _ _ _ _ _ _ _ _ hm) (.eqRefl _)).eqTrans ?_
  unfold cauchy
  refine coeff_map_sum f _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ?_
  ipra_enter [hi] with [h,hm] using [subst_coeffHom,subst_crossData,subst_jetMap]
  refine (congrInst2 f (cross_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (cross_at _ _ _ _ _ _ _ _ _ _).eqSymm)
  refine (coeff_map_mul f _ _ _ _ _ _ _ _ _ _ _ h).eqTrans ?_
  exact mul_pair_congr _ _ _ _
    (map_entry f _ _ _ _ (lt_of_le_of_lt (Common.le_of_lt_succ hi) hm))
    (map_entry f _ _ _ _ (lt_of_le_of_lt (Common.monus_le_self _ _) hm))

theorem jet_map_power (f : PTm 2) (Q D R S p I r s x N A m : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap f N x (jetPower Q D R S N A m) ≐ jetPower p I r s N (jetMap f N x A) m := by
  ipra_induct m using [subst_jetMap,subst_jetPower]
  · ipra_rw [jet_power_zero,jet_power_zero] using [subst_jetMap]
    exact jet_map_unit _ _ _ _ _ _ _ _ _ _ _ h
  · ipra_step [ih] with [h] using [subst_coeffHom,subst_jetMap,subst_jetPower]
    ipra_rw [jet_power_succ,jet_power_succ] using [subst_jetMap]
    exact (jet_map_mul _ _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
      (jet_mul_congr _ _ _ _ _ ih (.eqRefl _))

#print axioms jet_map_body
#print axioms subst_jetMap
#print axioms jet_map_at
#print axioms jet_map_identity_sequence
#print axioms jet_map_congr
#print axioms jet_map_zero
#print axioms jet_map_const
#print axioms jet_map_unit
#print axioms jet_map_add
#print axioms jet_map_mul
#print axioms jet_map_power

end LeanProofs.IPRA.Algebra.FiniteSeries
