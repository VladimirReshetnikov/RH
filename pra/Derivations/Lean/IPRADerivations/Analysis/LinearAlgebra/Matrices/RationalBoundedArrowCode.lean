import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductCode
import IPRADerivations.Core.Conjunction
import IPRADerivations.Core.InductTactics

/-! # Bounded pairs of canonical matrix codes

Multiplication on the left by the identity chooses one code per
matrix. Requiring the pair itself to be the code of its projections
excludes unused indices of the quadratic pairing function. Reversal
then exchanges the two codes and is literally involutive. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalBoundedArrowCode

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V C D m k l : PTm n}

def canon (A m : PTm n) := matMul (identityMat m) A m m m
def width (C : PTm n) := succ (pairT C C)
def swap (k : PTm n) := pairT (sndT k) (fstT k)

def valid (k m C : PTm n) :=
  (k ≐ pairT (fstT k) (sndT k)) ⋏ le (fstT k) C ⋏ le (sndT k) C ⋏
    (canon (fstT k) m ≐ fstT k) ⋏ (canon (sndT k) m ≐ sndT k)

ipra_subst canon [subst_matMul,subst_identityMat]
ipra_subst width [subst_pairT]
ipra_subst swap [subst_pairT,subst_fstT,subst_sndT]
ipra_subst valid [subst_pairT,subst_fstT,subst_sndT,subst_canon]

theorem canon_matEq (A m : PTm n) : Γ ⊢[PRAAx] matEq (canon A m) A m m :=
  matMul_id_left A m m

theorem canon_eq (e : Γ ⊢[PRAAx] matEq U V m m) :
    Γ ⊢[PRAAx] canon U m ≐ canon V m :=
  product_code (matMul_congr_right (identityMat m) m m m e)

theorem canon_mul (U V m r : PTm n) :
    Γ ⊢[PRAAx] canon (matMul U V m r m) m ≐ matMul U V m r m :=
  product_code (matMul_id_left (matMul U V m r m) m m)

theorem canon_idem (U m : PTm n) : Γ ⊢[PRAAx] canon (canon U m) m ≐ canon U m :=
  canon_mul (identityMat m) U m m

theorem valid_pair (hu : Γ ⊢[PRAAx] le U C) (hv : Γ ⊢[PRAAx] le V C)
    (cu : Γ ⊢[PRAAx] canon U m ≐ U) (cv : Γ ⊢[PRAAx] canon V m ≐ V) :
    Γ ⊢[PRAAx] valid (pairT U V) m C := by
  unfold valid
  ipra_rw [fst_pair U V,snd_pair U V] using [subst_pairT,subst_canon]
  exact ipra_and [Prf.eqRefl _,hu,hv,cu,cv]

theorem valid_canon (hu : Γ ⊢[PRAAx] le (canon U m) C) (hv : Γ ⊢[PRAAx] le (canon V m) C) :
    Γ ⊢[PRAAx] valid (pairT (canon U m) (canon V m)) m C :=
  valid_pair hu hv (canon_idem U m) (canon_idem V m)

theorem valid.bound (h : Γ ⊢[PRAAx] valid k m C) : Γ ⊢[PRAAx] lt k (width C) := by
  ipra_obtain ⟨code,hu,hv,_,_⟩ := h
  exact Order.lt_succ_of_le (le_congr code.eqSymm (.eqRefl _) (pairT_mono hu hv))

theorem swap_valid (h : Γ ⊢[PRAAx] valid k m C) : Γ ⊢[PRAAx] valid (swap k) m C := by
  ipra_obtain ⟨_,hu,hv,cu,cv⟩ := h
  exact valid_pair hv hu cv cu

theorem swap_swap (h : Γ ⊢[PRAAx] valid k m C) : Γ ⊢[PRAAx] swap (swap k) ≐ k :=
  (congrPairT (snd_pair (sndT k) (fstT k)) (fst_pair (sndT k) (fstT k))).eqTrans h.andE₁.eqSymm

theorem valid.ext (hk : Γ ⊢[PRAAx] valid k m C) (hl : Γ ⊢[PRAAx] valid l m D)
    (u : Γ ⊢[PRAAx] matEq (fstT k) (fstT l) m m) (v : Γ ⊢[PRAAx] matEq (sndT k) (sndT l) m m) :
    Γ ⊢[PRAAx] k ≐ l := by
  ipra_obtain ⟨ek,_,_,uk,vk⟩ := hk
  ipra_obtain ⟨el,_,_,ul,vl⟩ := hl
  exact ek.eqTrans ((congrPairT (uk.eqSymm.eqTrans ((canon_eq u).eqTrans ul))
    (vk.eqSymm.eqTrans ((canon_eq v).eqTrans vl))).eqTrans el.eqSymm)

#print axioms canon_matEq
#print axioms canon_eq
#print axioms canon_mul
#print axioms canon_idem
#print axioms valid_pair
#print axioms valid_canon
#print axioms valid.bound
#print axioms swap_valid
#print axioms swap_swap
#print axioms valid.ext

end LeanProofs.IPRA.Analysis.RationalBoundedArrowCode
