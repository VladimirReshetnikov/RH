import IPRADerivations.Algebra.FiniteSeries.WeightedMap

/-! # Reduce weighted series through a linear map

Allow different moduli and an arbitrary linear observation of
the coefficient vector. Multiplication takes place in the source
before applying the map. Only the additive and natural scalar
laws are used to collect the weighted rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def additiveReduction (f : PTm 2) (Q D p I x : PTm n) :=
  inst2 f (coeffZero Q D) x ≐ coeffZero p I ⋏
    Fm.all (Fm.all (homAdd f (Syn.shift (Syn.shift Q)) (Syn.shift (Syn.shift D))
      (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) (Syn.shift (Syn.shift x))
      (var 1) (var 0)))

omit [Coefficients] in
ipra_subst additiveReduction [subst_inst2,subst_coeffZero,subst_homAdd,Syn.subst_shift,Syn.shift_subst]

theorem additive_reduction_at (f : PTm 2) (Q D p I x A B : PTm n)
    (h : Γ ⊢[PRAAx] additiveReduction f Q D p I x) :
    Γ ⊢[PRAAx] inst2 f (coeffAdd Q D A B) x ≐ coeffAdd p I (inst2 f A x) (inst2 f B x) := by
  have law := h.andE₂
  change Γ ⊢[PRAAx] homAdd f Q D p I x A B
  ipra_elims law at [A,B] using [subst_homAdd]

theorem additive_map_zero (f : PTm 2) (Q D p I x N : PTm n)
    (h : Γ ⊢[PRAAx] additiveReduction f Q D p I x) :
    Γ ⊢[PRAAx] jetMap f N x (jetZero Q D N) ≐ jetZero p I N := by
  refine sequence_congr_bounded (jetMapBody f) (var 1) _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_additiveReduction,subst_jetZero,subst_coeffZero]
  refine (jet_map_body f _ _ _).eqTrans ?_
  exact (congrInst2 f (jet_zero_at _ _ _ _ hi) (.eqRefl _)).eqTrans h.andE₁

theorem additive_map_add (f : PTm 2) (Q D p I x N A B : PTm n)
    (h : Γ ⊢[PRAAx] additiveReduction f Q D p I x) :
    Γ ⊢[PRAAx] jetMap f N x (jetAdd Q D N A B) ≐
      jetAdd p I N (jetMap f N x A) (jetMap f N x B) := by
  refine sequence_congr_bounded (jetMapBody f) jetAddBody _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_additiveReduction,subst_jetAdd,subst_jetAddData,subst_jetMap]
  refine (jet_map_body f _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  refine (congrInst2 f (jet_add_at _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  exact (additive_reduction_at f _ _ _ _ _ _ _ h).eqTrans
    (sum_congr _ _ (jet_map_at f _ _ _ _ hi).eqSymm (jet_map_at f _ _ _ _ hi).eqSymm)

theorem additive_map_sum (f g u : PTm 2) (Q D p I x N m y z : PTm n)
    (h : Γ ⊢[PRAAx] additiveReduction f Q D p I x)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetMap f (Syn.shift N) (Syn.shift x) (inst2 g (var 0) (Syn.shift y)) ≐
        inst2 u (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] jetMap f N x (jetSum g Q D N m y) ≐ jetSum u p I N m z := by
  ipra_induct_upto m using [subst_jetMap,subst_jetSum]
  · refine (jet_map_congr f _ _ (jet_sum_zero g Q D N y)).eqTrans ?_
    exact (additive_map_zero _ _ _ _ _ _ _ h).eqTrans (jet_sum_zero u p I N z).eqSymm
  · ipra_step [ih,hi] with [h] using [subst_additiveReduction,subst_jetMap,subst_jetSum]
    refine (jet_map_congr f _ _ (jet_sum_succ g _ _ _ _ _)).eqTrans
      (Prf.eqTrans ?_ (jet_sum_succ u _ _ _ _ _).eqSymm)
    exact (additive_map_add _ _ _ _ _ _ _ _ _ h).eqTrans
      (jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi))

theorem additive_map_weighted (f a b : PTm 2) (Q D p I x N m W y z : PTm n)
    (h : Γ ⊢[PRAAx] additiveReduction f Q D p I x)
    (scales : Γ ⊢[PRAAx] scaleFamily f Q D p I x)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetMap f (Syn.shift N) (Syn.shift x) (inst2 a (var 0) (Syn.shift y)) ≐
        inst2 b (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] jetMap f N x (weightedSum a Q D N m W y) ≐ weightedSum b p I N m W z := by
  unfold weightedSum
  refine additive_map_sum f (weightedBody a) (weightedBody b) Q D p I x N m
    (weightedData Q D N W y) (weightedData p I N W z) h ?_
  ipra_enter [hi] with [scales] using [subst_weightedData,subst_scaleFamily]
  ipra_scope i sh Δ shifting [Q,D,p,I,N,W,x,y,z]
  have scale := scale_family_at f Q' D' p' I' x' (entry W' i) scales
  have eq := weighted_at (Γ := Δ) a Q' D' N' W' y' i
  refine (jet_map_congr f N' x' eq).eqTrans ?_
  refine (jet_map_scale f Q' D' p' I' x' N' _ (inst2 a i y') scale).eqTrans ?_
  exact (jet_scale_congr _ _ _ (.eqRefl _) (rows.allOpen.wk.impE hi)).eqTrans
    (weighted_at b p' I' N' W' z' i).eqSymm

#print axioms additive_reduction_at
#print axioms additive_map_zero
#print axioms additive_map_add
#print axioms additive_map_sum
#print axioms additive_map_weighted

end LeanProofs.IPRA.Algebra.FiniteSeries
