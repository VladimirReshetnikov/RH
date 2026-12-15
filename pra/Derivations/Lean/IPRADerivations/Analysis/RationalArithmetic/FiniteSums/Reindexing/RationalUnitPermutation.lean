import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCyclicShift
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalUnitPermutation

/-! # Rational sums reindexed by a unit modulo the length

The summands can be different programs with independent parameters.
The modulus and multiplier need not be projections of either parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalUnitPermutation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.UnitResiduePermutation
  (mulBody mul_body_at sum_permutation)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalPermutationSum (mappedBody inst2_mappedBody)
open RationalGaussianEmbedding (subst_embed)
open RationalGaussianRealPart (embedBody embed_congr embed_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def multiplier : PTm 1 := fstT (fstT (var 0))
private def modulus : PTm 1 := sndT (fstT (var 0))
private def payload (a N x : PTm n) := pairT (pairT a N) x
ipra_subst payload

private theorem decode (a N x : PTm n) :
    (Γ ⊢[PRAAx] inst1 multiplier (payload a N x) ≐ a) ∧
    (Γ ⊢[PRAAx] inst1 modulus (payload a N x) ≐ N) := by
  simp only [inst1,multiplier,modulus,payload,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  have h := fst_pair (Γ := Γ) (pairT a N) x
  exact ⟨h.fstE,h.sndE⟩

private theorem permute (t : PTm 2) (N a x : PTm n) (hN : Γ ⊢[PRAAx] le two N)
    (ha : Γ ⊢[PRAAx] gcd a N ≐ one) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (mappedBody t (mulBody multiplier modulus)) N (payload a N x) ≐
      GaussianRationalFiniteSum.sum t N (payload a N x) := by
  obtain ⟨u,v⟩ := decode (Γ := Γ) a N x
  exact (sum_index_congr _ v.eqSymm (.eqRefl _)).eqTrans
    ((sum_permutation t multiplier modulus _ (le_congr (.eqRefl _) v.eqSymm hN)
      ((congrGcd u v).eqTrans ha)).eqTrans (sum_index_congr _ v (.eqRefl _)))

private def unpack (t : PTm 2) : PTm 2 := inst2 t (var 0) (sndT (var 1))

private theorem unpack_at (t : PTm 2) (N a x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (unpack t) i (payload a N x) ≐ inst2 t i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i,payload a N x] (unpack t) ≐ _
  simp only [unpack,payload,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 t (.eqRefl i) (snd_pair _ _)

private theorem mapped_at (t : PTm 2) (N a x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (mappedBody (unpack t) (mulBody multiplier modulus)) i (payload a N x) ≐
      inst2 t (rem (a*i) N) x := by
  rw [inst2_mappedBody,mul_body_at]
  obtain ⟨u,v⟩ := decode (Γ := Γ) a N x
  exact (unpack_at _ _ _ _ _).eqTrans
    (congrInst2 t (congrAp2 remF (congrMul u (.eqRefl i)) v) (.eqRefl x))

theorem sum_eq_of_unit (f g : PTm 2) (N a x y : PTm n) (hN : Γ ⊢[PRAAx] le two N)
    (ha : Γ ⊢[PRAAx] gcd a N ≐ one)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (rem (Syn.shift a * var 0) (Syn.shift N)) (Syn.shift x) ≐
        inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum f N x ≐ RationalFiniteSum.sum g N y := by
  apply RationalCyclicShift.sum_eq_of_embed
  have p := permute (unpack (embedBody f)) N a x hN ha
  refine (embed_sum f N x).eqTrans ((Prf.eqTrans p ?_).eqSymm.eqTrans
    (Prf.eqTrans ?_ (embed_sum g N y).eqSymm))
  · refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [_hi] using [subst_payload]
    exact unpack_at _ _ _ _ _
  · refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_payload]
    ipra_scope i sh Δ shifting [N,a,x]
    have z := mapped_at (Γ := Δ) (embedBody f) N' a' x' i
    rw [inst2_mappedBody,mul_body_at] at z
    refine z.eqTrans ?_
    simpa only [inst2,embedBody,subst_embed,Syn.shift,i,sh,Δ,a',N',x'] using embed_congr (h.allOpen.wk.impE hi)

#print axioms sum_eq_of_unit

end LeanProofs.IPRA.Analysis.RationalUnitPermutation
