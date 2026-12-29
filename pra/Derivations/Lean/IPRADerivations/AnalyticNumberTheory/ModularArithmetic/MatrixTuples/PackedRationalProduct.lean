import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalEntries
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ResidueProducts
import IPRADerivations.Core.Chain

/-! # Products of locally integral rational matrices at finite precision

Each rational dot product agrees with the natural dot product of the
packed representatives. Taking the remainder once, after summation,
gives the packed matrix product even at precision zero. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalMatrixAlgebra (matMul subst_matMul matMul_cell matMul_term integralRect
  subst_integralRect integralRect_at integralRect_matMul)
open RationalPrimeDivisibility (agreesAt subst_agreesAt agree_congr agree_sum product_agreement
  scalarResidue scalar_residue scalar_residue_lt residues q_agree_embed agree_chain reverse_agreement)
open RationalRowSpanGaussianEmbedding (columnBody)
open RationalSignedInteger (natCode subst_natCode natCode_congr natural_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B m l d i j : PTm n}

private theorem sum_agreement (f g : PTm 2) (p k l x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift l) ⟶
      agreesAt (Syn.shift p) (Syn.shift k)
        (inst2 f (var 0) (Syn.shift x)) (natCode (inst2 g (var 0) (Syn.shift y))))) :
    Γ ⊢[PRAAx] agreesAt p k (RationalFiniteSum.sum f l x) (natCode (ap2 (sumF g) l y)) := by
  refine agree_congr (.eqRefl _) (natural_sum (natCode g) g l y y ?_)
    (agree_sum f (natCode g) p k l x y hp ?_)
  · ipra_enter [_hi] using [RationalFiniteSum.subst_term,subst_natCode,subst_inst2]
    simp only [RationalFiniteSum.term,inst2,subst_natCode]
    exact .eqRefl _
  · simpa only [inst2,subst_natCode] using h

private theorem dot_agreement (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m l) (hb : Γ ⊢[PRAAx] integralRect p B l d)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] agreesAt p k (cell (matMul A B m l d) i j)
      (natCode (dot (pw p k) m l (localPack p k m l A) (localPack p k l d B) i j)) := by
  refine agree_congr (matMul_cell _ _ _ _ _ _ _ hi hj).eqSymm (.eqRefl _) ?_
  refine sum_agreement columnBody factor p k l (columnData B (MasterCertificate.entry A i) j)
    (pairT (pairT i j) (args (pw p k) m l (localPack p k m l A) (localPack p k l d B))) hp ?_
  ipra_enter [hr] with [hp,ha,hb,hi,hj] using [subst_agreesAt,subst_inst2,subst_natCode,
    subst_columnData,MasterCertificate.subst_entry,subst_args,subst_localPack,subst_ap2,
    subst_prime,subst_integralRect]
  ipra_scope r sh Δ shifting [k,A,B,i,j]
  have a := integralRect_at ha hi hr
  have b := integralRect_at hb hr hj
  refine agree_congr (matMul_term A' B' i' j' r).eqSymm (natCode_congr ?_)
    (product_agreement hp a (scalar_residue _ k' _ hp a) (scalar_residue _ k' _ hp b))
  exact (congrMul (localPack_at k' A' hp hi hr).eqSymm (localPack_at k' B' hp hr hj).eqSymm).eqTrans
    (factor_at _ _ _ _ _ _ _ _).eqSymm

theorem localPack_dot (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m l) (hb : Γ ⊢[PRAAx] integralRect p B l d)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] scalarResidue p k (cell (matMul A B m l d) i j) ≐
      rem (dot (pw p k) m l (localPack p k m l A) (localPack p k l d B) i j) (pw p k) := by
  have h := integralRect_at (integralRect_matMul _ _ _ _ _ _ hp ha hb) hi hj
  have e := agree_chain hp (reverse_agreement hp (scalar_residue _ k _ hp h))
    (dot_agreement k hp ha hb hi hj)
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) k
  exact (Division.div_mod_of_lt pos (scalar_residue_lt _ k _ hp)).andE₂.eqSymm.eqTrans
    (residues hp (q_agree_embed hp e))

theorem localPack_mul (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m l) (hb : Γ ⊢[PRAAx] integralRect p B l d) :
    Γ ⊢[PRAAx] localPack p k m d (matMul A B m l d) ≐
      mul (pw p k) m l d (localPack p k m l A) (localPack p k l d B) := by
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine ext hq (localPack_lt k m d _ hp) (mul_lt _ _ _ _ _ hq) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hq,ha,hb] using [subst_prime,subst_integralRect,subst_ap2,
    subst_entry,subst_mul,subst_localPack,subst_matMul]
  exact ipra_chain [localPack_at _ _ hp hi hj, localPack_dot _ hp ha hb hi hj,
    ← mul_at _ _ _ hq hi hj]

#print axioms localPack_dot
#print axioms localPack_mul

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
