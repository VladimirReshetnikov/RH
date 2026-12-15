import IPRADerivations.Foundations.RuntimePermutationWords
import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics

/-! # The checked permutation induced by a unit modulo m

The word enumerates the residues of a i for 0 ≤ i < m. An inverse
for a suffices for the range, distinctness and digit calculations. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length subst_sequence)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (horizon digit permutationBit encode encode_bound encode_decode range tuple encoded_tuple checker_reflection)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def residueRow : PTm 2 := rem (fstT (var 1) * var 0) (sndT (var 1))

private def residueTable (m a : PTm n) := sequence residueRow m (pairT a m)

ipra_subst residueTable [subst_sequence]

def residuePermutation (m a : PTm n) := encode (residueTable m a) m
ipra_subst residuePermutation [subst_residueTable,LeanProofs.IPRA.Foundations.RuntimePermutationWords.subst_encode]

private theorem residue_at (m a i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (residueTable m a) i ≐ rem (a*i) m := by
  refine (sequence_decode residueRow hi).eqTrans ?_
  ipra_eval [residueRow,rem,subst_ap2]

theorem undo_residue_product (m a b i : PTm n) (hm : Γ ⊢[PRAAx] le two m)
    (inv : Γ ⊢[PRAAx] rem (a*b) m ≐ one) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rem (b*(a*i)) m ≐ i := by
  have pos := Common.pos_of_one_le (le_trans Common.one_le_two hm)
  have eq : Γ ⊢[PRAAx] b*(a*i) ≐ a*b*i := by ipra_ring
  refine (congrAp2 remF eq (.eqRefl _)).eqTrans ?_
  refine (rem_mul_congr_both pos (inv.eqTrans (rem_of_lt pos hm).eqSymm) (.eqRefl _)).eqTrans ?_
  exact (congrAp2 remF (one_mul _) (.eqRefl _)).eqTrans (rem_of_lt pos hi)

private theorem residue_range (m a : PTm n) (hm : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] range (residueTable m a) m := by
  unfold range residueTable
  ipra_enter [hi] with [hm] using [LeanProofs.IPRA.Foundations.MasterCertificate.subst_sequence]
  refine lt_congr (residue_at _ _ _ hi).eqSymm (.eqRefl _) ?_
  exact (div_mod_at (Common.pos_of_one_le (le_trans Common.one_le_two hm))).andE₂

theorem residue_permutation (m a b : PTm n) (hm : Γ ⊢[PRAAx] le two m)
    (inv : Γ ⊢[PRAAx] rem (a*b) m ≐ one) :
    let w := residuePermutation m a
    Γ ⊢[PRAAx] lt w (horizon m) ⋏ permutationBit m w ≐ one := by
  intro w
  have ran := residue_range m a hm
  refine .andI (encode_bound _ _ ran) ((checker_reflection _ _).iffMpr (encoded_tuple _ _ ?_))
  refine .andI (sequence_length _ _ _) (.andI ran ?_)
  unfold LeanProofs.IPRA.Foundations.RuntimePermutationWords.distinct
    LeanProofs.IPRA.Foundations.RuntimePermutationWords.distinctFrom residueTable
  ipra_enter [hi,hj,ne] with [hm,inv] using [LeanProofs.IPRA.Foundations.MasterCertificate.subst_sequence,rem]
  ipra_scope [i,j] sh Δ shifting [m,a]
  have hjm := le_trans hj (le_trans (le_of_eq_add (succ_eq_add_one i)) hi)
  have e := (residue_at m' a' _ hi).eqSymm.eqTrans (ne.eqTrans (residue_at m' a' _ hjm))
  have pos := Common.pos_of_one_le (le_trans Common.one_le_two hm)
  have g := (undo_residue_product _ _ _ _ hm inv hi).eqSymm.eqTrans
    ((rem_mul_congr_both pos (.eqRefl _) e).eqTrans (undo_residue_product _ _ _ _ hm inv hjm))
  exact lt_irrefl _ _ (lt_congr (.eqRefl _) g hj)

theorem residue_permutation_digit (m a i : PTm n) (hm : Γ ⊢[PRAAx] le two m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] digit m (residuePermutation m a) i ≐ rem (a*i) m :=
  (encode_decode _ _ _ (residue_range m a hm) hi).eqTrans (residue_at _ _ _ hi)

#print axioms undo_residue_product
#print axioms residue_permutation
#print axioms residue_permutation_digit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
