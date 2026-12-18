import IPRADerivations.Analysis.Polynomials.Valuations.TropicalProduct.Convolution

/-!
# A single Gauss profile for a family

X(i,z) addresses the i-th coefficient list. The primitive recursive
product reads one list per step. Its Gauss value is the sum over the
family, and its last index dominates the corresponding sum.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.TropicalProduct

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N d : PTm n}

def length (N K : PTm n) := succ (K*N)
ipra_subst length

private def seed : PTm 1 := sequence (var 1) one valZero

private def address (X : PTm 2) (i z : PTm n) := inst2 X i z
ipra_subst address [subst_inst2]

private def update (f X : PTm 2) : PTm 3 :=
  let N := fstT (var (n := 3) 2)
  convolution list f (length N (var 0)) N (var 1) (address X (var 0) (sndT (var 2)))

def product (f X : PTm 2) (N K z : PTm n) := ap2 (rec2 seed (update f X)) K (pairT N z)
ipra_subst product

theorem product_zero (f X : PTm 2) (N z : PTm n) :
    Γ ⊢[PRAAx] product f X N zero z ≐ sequence (var 1) one valZero := by
  ipra_eval [product,seed,subst_sequence]

theorem product_succ (f X : PTm 2) (N K z : PTm n) :
    Γ ⊢[PRAAx] product f X N (succ K) z ≐
      convolution list f (length N K) N (product f X N K z) (inst2 X K z) := by
  ipra_eval [product,update,subst_convolution,subst_length,subst_address]

def payload (N z s d : PTm n) := pairT (pairT N z) (pairT s d)
ipra_subst payload

def values (f X : PTm 2) : PTm 2 :=
  let a := fstT (var (n := 2) 1)
  let b := sndT (var (n := 2) 1)
  gaussVal f (fstT a) (address X (var 0) (sndT a)) (fstT b) (sndT b)

def indices (f X : PTm 2) : PTm 2 :=
  let a := fstT (var (n := 2) 1)
  let b := sndT (var (n := 2) 1)
  gaussMaxIdx f (fstT a) (address X (var 0) (sndT a)) (fstT b) (sndT b)

theorem values_at (f X : PTm 2) (N z s d i : PTm n) :
    Γ ⊢[PRAAx] inst2 (values f X) i (payload N z s d) ≐ gaussVal f N (inst2 X i z) s d := by
  ipra_eval [values,payload,subst_gaussVal,subst_address]

theorem indices_at (f X : PTm 2) (N z s d i : PTm n) :
    Γ ⊢[PRAAx] inst2 (indices f X) i (payload N z s d) ≐ gaussMaxIdx f N (inst2 X i z) s d := by
  ipra_eval [indices,payload,subst_gaussMaxIdx,subst_address]

def mass (f X : PTm 2) (N K z s d : PTm n) := valSum (values f X) K (payload N z s d)
ipra_subst mass [subst_valSum,subst_payload]

def degree (f X : PTm 2) (N K z s d : PTm n) := ap2 (sumF (indices f X)) K (payload N z s d)
ipra_subst degree [subst_payload]

theorem mass_succ (f X : PTm 2) (N K z s d : PTm n) :
    Γ ⊢[PRAAx] mass f X N (succ K) z s d ≐
      valAdd (mass f X N K z s d) (gaussVal f N (inst2 X K z) s d) := by
  refine (valSum_succ _ _ _).eqTrans ?_
  ipra_rw [values_at] using [subst_valAdd]

theorem degree_succ (f X : PTm 2) (N K z s d : PTm n) :
    Γ ⊢[PRAAx] degree f X N (succ K) z s d ≐
      degree f X N K z s d + gaussMaxIdx f N (inst2 X K z) s d :=
  (sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) (indices_at _ _ _ _ _ _ _))

private theorem seed_value (s : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] valEq (gaussVal list one (sequence (var 1) one valZero) s d) valZero := by
  refine .andI (valLE_trans (gaussVal_le_weight _ _ _ _ (i := zero) (le_refl _)) ?_) (valLE_zero_left _)
  have a : Γ ⊢[PRAAx] inst2 list zero (sequence (var 1) one valZero) ≐ valZero :=
    (list_at _ _).eqTrans (sequence_decode (var 1) (le_refl _))
  unfold gaussWeight
  ipra_rw [a] using [subst_valLE,subst_valAdd]
  exact valLE_trans (valAdd_zero_left _).andE₁
    (valLE_valFin _ _ zero one hd (le_refl _) (by ipra_le sl (le_refl zero)))

def bounds (f X : PTm 2) (N K z s d : PTm n) :=
  valEq (gaussVal list (length N K) (product f X N K z) s d) (mass f X N K z s d) ⋏
  le (degree f X N K z s d) (gaussMaxIdx list (length N K) (product f X N K z) s d)
ipra_subst bounds [subst_valEq,subst_gaussVal,subst_gaussMaxIdx,subst_length,subst_product,subst_mass,subst_degree]

private theorem first (f X : PTm 2) (N z s : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] bounds f X N zero z s d := by
  unfold bounds length
  ipra_rw [zero_mul,product_zero] using [subst_valEq,subst_gaussVal,subst_gaussMaxIdx]
  exact .andI (valEq_trans (seed_value _ hd) (valEq_of_eq (valSum_zero _ _).eqSymm))
    (le_congr (sum_zero _ _).eqSymm (.eqRefl _) (zero_le _))

private theorem extend (f X : PTm 2) (K z s : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (ih : Γ ⊢[PRAAx] bounds f X N K z s d) :
    Γ ⊢[PRAAx] bounds f X N (succ K) z s d := by
  have e : Γ ⊢[PRAAx] length N (succ K) ≐ length N K+N := by
    unfold length
    ipra_ring
  have b := convolution_bounds list f (product f X N K z) (inst2 X K z) s hd
    (Common.one_le_succ (K*N)) hN
  unfold bounds
  ipra_rw [e,product_succ,mass_succ,degree_succ] using [subst_valEq,subst_gaussVal,subst_gaussMaxIdx]
  exact .andI (valEq_trans b.andE₁ (valAdd_congr ih.andE₁ (valEq_refl _)))
    (le_trans (add_le_add_right _ ih.andE₂) b.andE₂)

theorem product_bounds (f X : PTm 2) (K z s : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) : Γ ⊢[PRAAx] bounds f X N K z s d := by
  ipra_induct K (⟨valEq_QF _ _,le_QF _ _⟩) using [subst_bounds]
  · exact first _ _ _ _ _ hd
  · ipra_step [ih] with [hd,hN] using [subst_bounds]
    exact extend _ _ _ _ _ hd hN ih

#print axioms product_bounds

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.TropicalProduct
