import IPRADerivations.Algebra.FiniteSeries.Associativity

/-! # Finite coefficient tables and product truncation -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def jetAddData (q F A B : PTm n) := pairT (pairT q F) (pairT A B)
omit [Coefficients] in
ipra_subst jetAddData

def jetAddBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  coeffAdd (fstT a) (sndT a) (entry (fstT b) (var 0)) (entry (sndT b) (var 0))

theorem jet_add_body (q F A B i : PTm n) :
    Γ ⊢[PRAAx] inst2 jetAddBody i (jetAddData q F A B) ≐ coeffAdd q F (entry A i) (entry B i) := by
  ipra_eval [jetAddBody,jetAddData,subst_coeffAdd,subst_entry]

def jetAdd (q F N A B : PTm n) := sequence jetAddBody N (jetAddData q F A B)
omit [Coefficients] in
ipra_subst jetAdd [subst_sequence,subst_jetAddData]

theorem jet_add_at (q F N A B i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetAdd q F N A B) i ≐ coeffAdd q F (entry A i) (entry B i) :=
  (sequence_decode jetAddBody hi).eqTrans (jet_add_body q F A B i)

def jetScaleData (q F a A : PTm n) := pairT (pairT q F) (pairT a A)
omit [Coefficients] in
ipra_subst jetScaleData

def jetScaleBody : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  coeffScale (fstT u) (sndT u) (fstT v) (entry (sndT v) (var 0))

theorem jet_scale_body (q F a A i : PTm n) :
    Γ ⊢[PRAAx] inst2 jetScaleBody i (jetScaleData q F a A) ≐ coeffScale q F a (entry A i) := by
  ipra_eval [jetScaleBody,jetScaleData,subst_coeffScale,subst_entry]

def jetScale (q F N a A : PTm n) := sequence jetScaleBody N (jetScaleData q F a A)
omit [Coefficients] in
ipra_subst jetScale [subst_sequence,subst_jetScaleData]

theorem jet_scale_at (q F N a A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetScale q F N a A) i ≐ coeffScale q F a (entry A i) :=
  (sequence_decode jetScaleBody hi).eqTrans (jet_scale_body q F a A i)

def jetActData (q F R S X A : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT X A)
omit [Coefficients] in
ipra_subst jetActData

def jetActBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  coeffMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (entry (sndT c) (var 0))

theorem jet_act_body (q F R S X A i : PTm n) :
    Γ ⊢[PRAAx] inst2 jetActBody i (jetActData q F R S X A) ≐ coeffMul q F R S X (entry A i) := by
  ipra_eval [jetActBody,jetActData,subst_coeffMul,subst_entry]

def jetAct (q F R S N X A : PTm n) :=
  sequence jetActBody N (jetActData q F R S X A)
omit [Coefficients] in
ipra_subst jetAct [subst_sequence,subst_jetActData]

theorem jet_act_at (q F R S N X A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetAct q F R S N X A) i ≐ coeffMul q F R S X (entry A i) :=
  (sequence_decode jetActBody hi).eqTrans (jet_act_body q F R S X A i)

theorem jet_add_congr (q F N : PTm n) {A B A' B' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] jetAdd q F N A B ≐ jetAdd q F N A' B' := by
  ipra_congr (jetAdd (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q,.eqRefl F,.eqRefl N,hA,hB]

theorem jet_scale_congr (q F N : PTm n) {a a' A A' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hA : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] jetScale q F N a A ≐ jetScale q F N a' A' := by
  ipra_congr (jetScale (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q,.eqRefl F,.eqRefl N,ha,hA]

theorem jet_add_comm (q F N A B : PTm n) :
    Γ ⊢[PRAAx] jetAdd q F N A B ≐ jetAdd q F N B A := by
  apply sequence_congr_bounded jetAddBody jetAddBody
  ipra_enter [_hi] using [subst_jetAddData]
  refine (jet_add_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  exact add_comm_vec _ _ _ _

theorem jet_add_assoc (q F N A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAdd q F N (jetAdd q F N A B) C ≐ jetAdd q F N A (jetAdd q F N B C) := by
  apply sequence_congr_bounded jetAddBody jetAddBody
  ipra_enter [hi] with [hq] using [subst_jetAddData,subst_jetAdd]
  ipra_scope i sh Δ shifting [q,F,N,A,B,C]
  refine (jet_add_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  exact (sum_congr _ _ (jet_add_at q' F' N' A' B' i hi) (.eqRefl _)).eqTrans
    ((add_assoc_vec _ _ _ _ _ hq).eqTrans (sum_congr _ _ (.eqRefl _) (jet_add_at q' F' N' B' C' i hi).eqSymm))

theorem jet_scale_add (q F N a b A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N (a+b) A ≐ jetAdd q F N (jetScale q F N a A) (jetScale q F N b A) := by
  apply sequence_congr_bounded jetScaleBody jetAddBody
  ipra_enter [hi] with [hq] using [subst_jetScaleData,subst_jetAddData,subst_jetScale]
  ipra_scope i sh Δ shifting [q,F,N,a,b,A]
  refine (jet_scale_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  exact (scalar_add_vec _ _ _ _ _ hq).eqTrans (sum_congr _ _
    (jet_scale_at q' F' N' a' A' i hi).eqSymm (jet_scale_at q' F' N' b' A' i hi).eqSymm)

def jetEntry : PTm 2 := entry (var 1) (var 0)

omit [Coefficients] in
theorem jet_entry (A m : PTm n) :
    Γ ⊢[PRAAx] inst2 jetEntry m A ≐ entry A m := by
  ipra_eval [jetEntry,subst_entry]

/-- The multiplication program stores the first N coefficients.
The two source tables may be longer. -/
def jetMul (q F R S N A B : PTm n) :=
  sequence (productBody jetEntry jetEntry) N (productData q F R S A B)
omit [Coefficients] in
ipra_subst jetMul [subst_sequence,subst_productData]

theorem jet_mul_at (q F R S N A B m : PTm n) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N A B) m ≐ cauchy jetEntry jetEntry q F R S A B m :=
  (sequence_decode _ hm).eqTrans (product_at _ _ _ _ _ _ _ _ _)

omit [Coefficients] in
/-- Decoding the intermediate table under a product only needs the
prefix through the requested output order. -/
theorem jet_read (f : PTm 2) (N x m : PTm n) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 jetEntry (var 0) (Syn.shift (sequence f N x)) ≐ inst2 f (var 0) (Syn.shift x)) := by
  ipra_enter [hi] with [hm] using [subst_sequence]
  exact (jet_entry _ _).eqTrans (sequence_decode f (lt_of_le_of_lt (Common.le_of_lt_succ hi) hm))

theorem jet_mul_comm (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetMul q F R S N A B ≐ jetMul q F R S N B A := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hm] with [hq,hF] using [subst_productData]
  exact (product_at _ _ _ _ _ _ _ _ _).eqTrans
    ((cauchy_comm _ _ _ _ _ _ _ _ _ hq hF).eqTrans (product_at _ _ _ _ _ _ _ _ _).eqSymm)

theorem jet_mul_congr (q F R S N : PTm n) {A B A' B' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] jetMul q F R S N A B ≐ jetMul q F R S N A' B' := by
  ipra_congr (jetMul (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [.eqRefl q,.eqRefl F,.eqRefl R,.eqRefl S,.eqRefl N,hA,hB]

theorem jet_mul_assoc (q F R S N A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] mul (mul A B) C ≐ mul A (mul B C) := by
  dsimp only
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hm] with [hq,hF,hR] using [subst_productData,subst_jetMul,pw]
  ipra_scope m sh Δ shifting [q,F,R,S,N,A,B,C]
  refine (product_at _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (product_at _ _ _ _ _ _ _ _ _).eqSymm)
  have refl (X : PTm (n+1)) : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 jetEntry (var 0) (Syn.shift X) ≐ inst2 jetEntry (var 0) (Syn.shift X)) := by
    ipra_enter [_hi]
    exact .eqRefl _
  refine .eqTrans (cauchy_congr _ _ _ _ _ _ _ _ _ _ _ _ _
    (jet_read _ _ _ _ hm) (refl C')) ?_
  exact (cauchy_assoc jetEntry jetEntry jetEntry q' F' R' S' A' B' C' m hq hF hR).eqTrans
    (cauchy_congr _ _ _ _ _ _ _ _ _ _ _ _ _ (refl A') (jet_read _ _ _ _ hm)).eqSymm

#print axioms jet_add_body
#print axioms jet_add_at
#print axioms jet_scale_body
#print axioms jet_scale_at
#print axioms jet_act_body
#print axioms jet_act_at
#print axioms jet_add_congr
#print axioms jet_scale_congr
#print axioms jet_add_comm
#print axioms jet_add_assoc
#print axioms jet_scale_add
#print axioms jet_entry
#print axioms jet_mul_at
#print axioms jet_read
#print axioms jet_mul_comm
#print axioms jet_mul_congr
#print axioms jet_mul_assoc

end LeanProofs.IPRA.Algebra.FiniteSeries
