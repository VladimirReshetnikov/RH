import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicAdjoint
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicSignedFrame

/-! # Finite frames of diagonal Hermitian spaces

Use just the two cleared point matrices X and Y. A right Gram
identity X X* = c² J implies X (X* J) = c² I for the diagonal
sign matrix J. This computes both inverse frames without inverting
the clearing factors modulo a prime power. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (signedColumns signed_columns_at signs qt_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orderField : PTm 2 := fstT (var 1)
def targetField : PTm 2 := fstT (sndT (var 1))
def sourceField : PTm 2 := fstT (sndT (sndT (var 1)))

theorem order_field (P U V x : PTm n) :
    Γ ⊢[PRAAx] inst2 orderField zero (frameArgs P U V x) ≐ P := by
  simp only [inst2,orderField,subst_fstT,Syn.subst_var]
  exact fst_pair P _

theorem target_field (P U V x : PTm n) :
    Γ ⊢[PRAAx] inst2 targetField zero (frameArgs P U V x) ≐ U := by
  simp only [inst2,targetField,subst_fstT,subst_sndT,Syn.subst_var]
  exact (congrFst (snd_pair P _)).eqTrans (fst_pair U _)

theorem source_field (P U V x : PTm n) :
    Γ ⊢[PRAAx] inst2 sourceField zero (frameArgs P U V x) ≐ V := by
  simp only [inst2,sourceField,subst_fstT,subst_sndT,Syn.subst_var]
  exact (congrFst ((congrSnd (snd_pair P _)).eqTrans (snd_pair U _))).eqTrans (fst_pair V _)

def reverseFrame (σ : ZB) (X : QBody) (size : PTm 2) :=
  signedColumns σ (adjoint X orderField size) size

theorem reverse_at (σ : ZB) (X : QBody) (size : PTm 2) (P U V x N p i j h : PTm n)
    (hn : Γ ⊢[PRAAx] inst2 size zero (frameArgs P U V x) ≐ N) (hj : Γ ⊢[PRAAx] lt j N) :
    let z := frameArgs P U V x
    Γ ⊢[PRAAx] QT.eqFm ((reverseFrame σ X size).cell (i*N+j) h (pairT p z))
      (scale (σ.val j z) ((adjointTerms X).sum (phi P) (adjointArgs P h (j*N+i) (pairT p z)))) := by
  intro z
  have e := adjoint_at X orderField size P N z p i j h (order_field _ _ _ _) hn hj
  refine qt_trans (signed_columns_at σ _ size N p z i j h hn hj) (.andI ?_ ?_)
  · ipra_zlc [scale] ZT.toZ Γ (σ.val j z) * e.andE₁
  · ipra_zlc [scale] ZT.toZ Γ (σ.val j z) * e.andE₂

def gramTests (wgt τ : ZB) (X Y : QBody) (T P U V c d x K p : PTm n) :=
  let z := frameArgs P U V x
  let a := -ZT.ofNat T
  let b : ZT n := ZT.ofNat one
  signedProduct wgt X (adjoint X orderField targetField) a b (ZT.ofNat c * ZT.ofNat c) P U V z K p ⋏
    signedProduct τ Y (adjoint Y orderField sourceField) a b (ZT.ofNat d * ZT.ofNat d) P V U z K p

ipra_subst gramTests [subst_signedProduct,frameArgs,subst_pairT,ZT.subst_neg,ZT.subst_ofNat,
  ZT.subst_mul]

theorem gram_frames (σ τ : ZB) (X Y : QBody) (T P U V c d x K p : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (hs : Γ ⊢[PRAAx] signs σ U (frameArgs P U V x)) (ht : Γ ⊢[PRAAx] signs τ V (frameArgs P U V x))
    (g : Γ ⊢[PRAAx] gramTests σ τ X Y T P U V c d x K p) :
    Γ ⊢[PRAAx] frameTests X (reverseFrame σ X targetField) Y (reverseFrame τ Y sourceField)
      (ZT.ofNat c * ZT.ofNat c) (ZT.ofNat d * ZT.ofNat d) T P U V (frameArgs P U V x) K p :=
  .andI (signed_inverse σ X _ targetField _ _ _ _ _ _ _ _ _ (target_field P U V x) hk hs g.andE₁)
    (signed_inverse τ Y _ sourceField _ _ _ _ _ _ _ _ _ (source_field P U V x) hk ht g.andE₂)

#print axioms order_field
#print axioms target_field
#print axioms source_field
#print axioms reverse_at
#print axioms gram_frames

end LeanProofs.IPRA.Analysis.CyclotomicFrame
