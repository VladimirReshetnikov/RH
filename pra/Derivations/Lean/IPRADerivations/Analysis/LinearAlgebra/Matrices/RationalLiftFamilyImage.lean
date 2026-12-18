import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftFamily
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftValuation
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaledRatios
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.WeightedRatios

/-! # Local charges for the same family of lift compressions

The partner may vary with the prime. Each volume is measured relative
to its own starting metric. Its determinant contributes only through the
difference of the two starting valuations.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (divide subst_divide)
open RationalFullRankSolver (fullColumns subst_fullColumns)
open RationalLocalClearing (restrictionCost subst_restrictionCost)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra (integralRect matEq matMul subst_integralRect subst_matEq subst_matMul)
open RationalMatrixTraceAndProjectors (metricGram metricProjector subst_metricGram subst_metricProjector)
open RationalPrimeFactors (scaled_ratio)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalProductValues (regular charges)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

structure Partner (n : ℕ) where
  H : PTm n
  V : PTm n
  U : PTm n
  m : PTm n
  F : PTm n
  X : PTm n
  d : PTm n
  ρ : PTm n

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S N x y u r z : PTm n}

def Partner.atEntry (P : Partner 2) (i r : PTm n) : Partner n :=
  ⟨inst2 P.H i r, inst2 P.V i r, inst2 P.U i r, inst2 P.m i r,
    inst2 P.F i r, inst2 P.X i r, inst2 P.d i r, inst2 P.ρ i r⟩

namespace Lift

def image (L : Lift n) (P : Partner n) (p S D D' t t' : PTm n) (price : ZT n) :=
  let g' := determinant (metricGram P.H P.V P.m L.k) L.k
  let cost := restrictionCost p (metricProjector P.H P.V P.m L.k) P.F P.m P.m P.d
  nonzero L.gram ⋏ nonzero g' ⋏ nonzero P.ρ ⋏ nonzero L.M ⋏
  rationalEq L.gram (multiply D t) ⋏ rationalEq g' (multiply D' t') ⋏
  matEq (pairing P.H P.V P.U P.m L.k)
    (scaleMat P.ρ (pairing L.H L.V L.U L.m L.k) L.k L.k) L.k L.k ⋏
  nonzero (determinant (pairing L.H L.V L.U L.m L.k) L.k) ⋏
  fullColumns P.F P.m P.d ⋏ integralRect p P.U P.m P.m ⋏
  matEq (matMul P.F P.X P.m P.d L.k) (matMul P.U P.V P.m P.m L.k) P.m L.k ⋏
  zle (ZT.ofNat S*(ZT.ofNat cost + value p t - value p t' -
    ZT.ofNat L.k*value p (divide L.M P.ρ))) price

theorem charge_of_image {L : Lift n} {P : Partner n} {D D' t t' : PTm n} {price : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] L.image P p S D D' t t' price) :
    Γ ⊢[PRAAx] nonzero D ⋏ nonzero D' ⋏
      zle (-(ZT.ofNat S*value p (multiply (divide D D') L.factor))) price := by
  dsimp only [image,gram] at h
  ipra_rcases h as ⟨hg,hg',hr,hm,e,e',pair,ha,hf,hu,im,cost⟩
  have floor := ratio_of_image hp hg hg' hr pair ha hm hf hu im
  refine scaled_ratio hp hg hg' e e' floor ?_
  ipra_zle zsl cost

def images (L : Lift 2) (P : Partner 2) (D D' t t' : PTm 2) (R : ZB)
    (p N S x y u r z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    (L.atEntry (var 0) (Syn.shift u)).image (P.atEntry (var 0) (Syn.shift r))
      (Syn.shift p) (Syn.shift S) (inst2 D (var 0) (Syn.shift x)) (inst2 D' (var 0) (Syn.shift y))
      (inst2 t (var 0) (Syn.shift x)) (inst2 t' (var 0) (Syn.shift y)) (R.val (var 0) (Syn.shift z)))

ipra_subst images [Syn.subst_shift,Syn.shift_subst,image,gram,atEntry,Partner.atEntry,
  subst_restrictionCost,subst_metricProjector,subst_nonzero,subst_determinant,subst_metricGram,
  subst_rationalEq,subst_multiply,subst_matEq,subst_pairing,subst_scaleMat,subst_fullColumns,
  subst_integralRect,subst_matMul,subst_value,subst_divide,ZT.subst_mul,ZT.subst_add,
  ZT.subst_sub,ZT.subst_ofNat,subst_inst2,ZB.subst_val]

theorem charges_of_image {L : Lift 2} {P : Partner 2} {D D' t t' : PTm 2} {R : ZB}
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] L.images P D D' t t' R p N S x y u r z) :
    Γ ⊢[PRAAx] regular D N x ⋏ regular D' N y ⋏ charges D D' L.factor R p N S x y u z := by
  unfold regular charges
  refine .andI ?_ (.andI ?_ ?_)
  all_goals
    ipra_enter [hi] with [hp] using [subst_prime]
    have a := charge_of_image hp (h.allOpen.wk.impE hi)
  · exact a.andE₁
  · exact a.andE₂.andE₁
  · rw [factor_at]
    exact a.andE₂.andE₂

#print axioms charge_of_image
#print axioms charges_of_image

end Lift

end LeanProofs.IPRA.Analysis.RationalLiftCompression
