import IPRADerivations.Foundations.BlockCoordinates
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTargetWord
import IPRADerivations.Foundations.FilteredKeyParameters
import IPRADerivations.Foundations.FiniteSetExponential

/-! # Counting labels refined by a regular action modulo K

A row has a label below D and a matrix. Within each label assume
that distinct retained rows have different regular actions at some
prime power. Only the first columns of the blocks cost digits. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.QBody (localWord subst_localWord local_word_bound localRect subst_localRect)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_lt)
open LeanProofs.IPRA.Foundations.BlockCoordinates (unpack_label)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def equalActions (A : QBody) (F : PTm 2) (P U K x i j : PTm n) :=
  localRect (target A) (target A) K (U*phi P) (U*phi P)
    (frameArgs P U U (inst2 F i x)) (frameArgs P U U (inst2 F j x))

ipra_subst equalActions [subst_localRect,frameArgs,phi,subst_pairT,subst_inst2]

def separatedAt (A : QBody) (F mask tag : PTm 2) (N P U K x z i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 mask (var 0) (Syn.shift x) ≐ zero) ⟶
    inst2 tag (Syn.shift i) (Syn.shift z) ≐ inst2 tag (var 0) (Syn.shift z) ⟶
    equalActions A F (Syn.shift P) (Syn.shift U) (Syn.shift K) (Syn.shift x)
      (Syn.shift i) (var 0) ⟶ Syn.shift i ≐ var 0)

def separated (A : QBody) (F mask tag : PTm 2) (N P U K x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 mask (var 0) (Syn.shift x) ≐ zero) ⟶
    separatedAt A F mask tag (Syn.shift N) (Syn.shift P) (Syn.shift U)
      (Syn.shift K) (Syn.shift x) (Syn.shift z) (var 0))

ipra_subst separatedAt [subst_equalActions]
ipra_subst separated [subst_separatedAt]

private def capacity (P U K : PTm n) := pw K (U*U*phi P+U*U*phi P)

ipra_subst capacity [phi,pw]

private def rowKey (A : QBody) (F tag : PTm 2) : PTm 6 :=
  inst2 tag (var 0) (var 5)*capacity (var 2) (var 3) (var 4) +
    localWord A (var 4) (var 3*var 3) (phi (var 2)) (inst2 F (var 0) (var 1))

private def key (A : QBody) (F tag : PTm 2) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 4 (var 1))) (rowKey A F tag)

private def params (x P U K z : PTm n) := pairT x (pairT P (pairT U (pairT K z)))

ipra_subst params [subst_pairT]

private theorem key_at (A : QBody) (F tag : PTm 2) (x P U K z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (key A F tag) i (params x P U K z) ≐
      inst2 tag i z*capacity P U K + localWord A K (U*U) (phi P) (inst2 F i x) := by
  refine (subst_pairVector_eq (k := 4) (rowKey A F tag) i ![x,P,U,K,z]).eqTrans ?_
  simp only [rowKey,subst_localWord,subst_capacity,phi,subst_ap2,subst_inst2,
    PTm.subst_add,PTm.subst_mul]
  exact .eqRefl _

private theorem key_match (A : QBody) (F tag : PTm 2) (x P U K z i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (e : Γ ⊢[PRAAx] inst2 (key A F tag) i (params x P U K z) ≐
      inst2 (key A F tag) j (params x P U K z)) :
    Γ ⊢[PRAAx] (inst2 tag i z ≐ inst2 tag j z) ⋏ equalActions A F P U K x i j := by
  have d := unpack_label (local_word_bound A K (U*U) (phi P) (inst2 F i x) hk)
    (local_word_bound A K (U*U) (phi P) (inst2 F j x) hk)
    ((key_at _ _ _ _ _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (key_at _ _ _ _ _ _ _ _ _)))
  exact .andI d.andE₁ ((local_word_iff_target A A P U U _ _ K hp hk).iffMp d.andE₂)

theorem target_count (A : QBody) (F mask tag : PTm 2) (N D P U K x z : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] boundedVia mask tag N D x z)
    (s : Γ ⊢[PRAAx] separated A F mask tag N P U K x z) :
    Γ ⊢[PRAAx] le (rank mask N x) (D*pw K (two*phi P*(U*U))) := by
  have e : Γ ⊢[PRAAx] U*U*phi P+U*U*phi P ≐ two*phi P*(U*U) := by ipra_ring
  refine le_congr (.eqRefl _) (congrMul (.eqRefl D) (congrAp2 powF e (.eqRefl K)))
    (rank_bound_via (key := key A F tag) (u := params x P U K z) ?_ ?_)
  · unfold boundedVia
    ipra_enter [hi,a] with [hk,h] using [subst_params,subst_boundedVia,phi,pw]
    ipra_scope i sh Δ shifting [x,P,U,K]
    exact lt_congr (key_at _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _)
      (pair_lt (key_lt_via h hi a) (local_word_bound A K' (U'*U') (phi P') (inst2 F i x') hk))
  have v := step_of_all (step_of_all s)
  simp only [List.map_cons,List.map_map,Fm.shift,subst_neg,Fm.subst_eq,subst_inst2,subst_lt,PTm.subst_zero] at v
  unfold distinctVia
  ipra_enter [_hi,_a] with [hp,hk] using [subst_params]
  unfold distinctFromVia
  ipra_enter [_hj,_b,eq] with [hp,hk] using [subst_params]
  have u := key_match A F tag _ _ _ _ _ _ _ hp hk eq
  exact (v.wk.impE u.andE₁).impE u.andE₂

#print axioms target_count

end LeanProofs.IPRA.Analysis.CyclotomicFrame
