import IPRADerivations.Algebra.QuadraticTensorFamily
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicSignedFrame
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBinomialAdjoint
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBinomialColumns

/-! # Diagonal Gram entries from quadratic norms

A single norm congruence for column j determines its entire
Gram column. Only the constant and sixth-root columns of the
regular representation enter this product. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale liftQ liftZ subst_args)
open LeanProofs.IPRA.Algebra.QuadraticTensorNorm (column normValue contract_norm familyNorm subst_familyNorm family_at)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (subst_remainder)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.BlockCoordinates (address)
open LeanProofs.IPRA.QBody
  (pairDiagonal qt_symm qt_trans product product_column_two selector congr_trans congr_of_eq)
open CyclotomicPowerMatrix (coefficient coefficient_delta sixth_root)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem norm_slot (e : ZT n) (i j m h : PTm n)
    (hh : Γ ⊢[PRAAx] lt h m) :
    Γ ⊢[PRAAx] QT.eqFm (scale (ZT.ofNat (eqb i j)) (QT.ofInt (e*ZT.ofNat (eqb h zero))))
      (selector (e*(ZT.ofNat one*ZT.ofNat one)) (j*m+zero) (i*m+h)) := by
  have u := address i j m h zero hh (le_trans (Common.one_le_succ h) hh)
  refine .andI ?_ ?_ <;> apply ZT.derive <;>
    simp [scale,QT.ofInt,selector,ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_natLit,
      natEq u,Q.mk_mul,map_mul]
  ring

theorem pair_gram_entry (A B : QBody) (order size offset : PTm 2)
    (T K P U V d p x i j h : PTm n) (e : ZT n)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (he : Γ ⊢[PRAAx] inst2 offset zero x ≐ d) (hp : Γ ⊢[PRAAx] le one P)
    (h6 : Γ ⊢[PRAAx] P ≐ num 6*d) (hd : Γ ⊢[PRAAx] lt d (phi P)) (hk : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U) (hh : Γ ⊢[PRAAx] lt h (phi P))
    (hn : Γ ⊢[PRAAx] normValue T K (A.val j (pairT p x)) (B.val j (pairT p x)) e) :
    let X := pairDiagonal A B size offset
    Γ ⊢[PRAAx] QBody.congr (product (target X) (source (adjoint X order size))
      (-ZT.ofNat T) (ZT.ofNat one) (U*phi P) (i*phi P+h) j
      (pairT p (frameArgs P U V x)) (pairT p (frameArgs P V U x)))
      (selector (e*(ZT.ofNat one*ZT.ofNat one)) (j*phi P+zero) (i*phi P+h)) K := by
  intro X
  let m := phi P
  let z := pairT p (frameArgs P U V x)
  let a := A.val j (pairT p x)
  let b := B.val j (pairT p x)
  let c := QT.conj (ZT.ofNat (one : PTm n))
  have h0 := le_trans (Common.one_le_succ _) hd
  have g := product_column_two (target X) (source (adjoint X order size)) (-ZT.ofNat T)
    (ZT.ofNat one) (QT.add (c a) (c b)) (QT.neg (c b)) (U*m) (i*m+h) j
    (j*m+zero) (j*m+d) z (pairT p (frameArgs P V U x))
    (Order.mul_add_lt_mul hj h0) (Order.mul_add_lt_mul hj hd) (by
      ipra_enter [hs] with [ho,hu,he,hp,h6,hd,hj] using [m,a,b,c,liftQ,liftZ,QBody.val,
        QT.conj,QT.add,QT.neg,ZT.subst_add,ZT.subst_neg,ZT.subst_mul,ZT.subst_ofNat,
        ZB.subst_val,frameArgs,phi,subst_pairT,subst_inst2]
      exact source_adjoint_pair A B order size offset _ _ _ _ _ _ _ _ ho hu he hp h6 hd hs hj)
  refine congr_trans (congr_of_eq hk g) (congr_trans (contract_norm T K a b
    ((target X).cell (i*m+h) (j*m+zero) z) ((target X).cell (i*m+h) (j*m+d) z)
    (ZT.ofNat (eqb i j)) (ZT.ofNat (eqb h zero)) (ZT.ofNat (eqb h d)) e hk hn ?_ ?_)
      (congr_of_eq hk (norm_slot e i j m h hh)))
  · refine qt_trans (qt_symm (source_full X P V U x p _ j hp (Order.mul_add_lt_mul hi hh)))
      (qt_trans (source_at X P V U x p i j h hh) (qt_trans
        (QBody.pair_at A B size offset U d p x i j h hu he hj) (.andI ?_ ?_)))
    all_goals ipra_lc [QBody.maskedPair,QBody.twoTerms,column,scale,QT.add,a,b]
  · have u := coefficient_delta P h d hp hh hd
    have v : Γ ⊢[PRAAx] ZT.eq (coefficient P h (d+d))
        (ZT.ofNat (eqb h d) - ZT.ofNat (eqb h zero)) := by
      ipra_zlc (sixth_root hp h6 hh).andE₁ + u - coefficient_delta P h zero hp hh h0
    refine qt_trans (target_pair A B size offset P U V d p x i h j d hu he hp hd hi hh hj hd)
      (.andI ?_ ?_) <;> apply ZT.derive <;>
      simp only [a,b,column,scale,QT.add,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq u,ZT.toZ_eq v]

#print axioms pair_gram_entry

private def columnEntry (X Y : QBody) (a b e : ZT n) (m K j t z w s : PTm n) :=
  QBody.congr (product X Y a b m s j z w) (selector e t s) K

ipra_subst columnEntry [QBody.congr,product,QBody.sum,QBody.termArgs,selector,subst_remainder,
  ZB.subst_sum,subst_args,subst_pairT,ZT.subst_mul,ZT.subst_ofNat,subst_eqb]

theorem pair_product (σ : ZB) (A B : QBody) (order size offset : PTm 2) (T K P U V d p x : PTm n)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (he : Γ ⊢[PRAAx] inst2 offset zero x ≐ d) (hp : Γ ⊢[PRAAx] le one P)
    (h6 : Γ ⊢[PRAAx] P ≐ num 6*d) (hd : Γ ⊢[PRAAx] lt d (phi P)) (hk : Γ ⊢[PRAAx] le one K)
    (hn : Γ ⊢[PRAAx] familyNorm σ A B T K U p x) :
    let X := pairDiagonal A B size offset
    Γ ⊢[PRAAx] signedProduct σ X (adjoint X order size) (-ZT.ofNat T) (ZT.ofNat one)
      (ZT.ofNat one*ZT.ofNat one) P U V x K p := by
  intro X
  unfold signedProduct
  ipra_enter [hj] with [ho,hu,he,hp,h6,hd,hk,hn] using [phi,subst_inst2,frameArgs,subst_pairT,
    liftZ,ZT.subst_mul,ZT.subst_neg,ZT.subst_ofNat,subst_familyNorm]
  ipra_scope j sh Δ shifting [T,K,P,U,V,d,p,x]
  unfold QBody.basisColumn
  ipra_enter [hs] with [ho,hu,he,hp,h6,hd,hk,hn,hj] using [phi,subst_inst2,frameArgs,subst_pairT,
    liftZ,ZT.subst_mul,ZT.subst_neg,ZT.subst_ofNat,ZB.subst_val,subst_familyNorm]
  ipra_scope s up Θ
  have r := ZB.rowMajor_index (up U') (phi (up P')) s hs
  change Θ ⊢[PRAAx] columnEntry (target X) (source (adjoint X order size))
    (-ZT.ofNat (up T')) (ZT.ofNat one) (σ.val (up j) (up x')*(ZT.ofNat one*ZT.ofNat one))
    (up U'*phi (up P')) (up K') (up j) (up j*phi (up P')+zero)
    (pairT (up p') (frameArgs (up P') (up U') (up V') (up x')))
    (pairT (up p') (frameArgs (up P') (up V') (up U') (up x'))) s
  ipra_rw [r.andE₂.andE₂] using [subst_columnEntry]
  exact pair_gram_entry A B order size offset _ _ _ _ _ _ _ _ _ _ _ _
    ho hu he hp h6 hd hk r.andE₁ hj r.andE₂.andE₁ (family_at hn hj)

#print axioms pair_product

end LeanProofs.IPRA.Analysis.CyclotomicFrame
