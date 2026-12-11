import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourDiskCover
import IPRADerivations.Core.SumTactics

/-! Count the compact occurrences with multiplicity. Each row
of the incidence matrix has a hit when its root is in the zone.
The columns count the actual normalized root selections. Reflect
the row enumeration because normalization reverses the list. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourDiskSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append append_length append_left append_right)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open CountedDiskNormalizedRootPartition (mask mask_entry filtered_length inside_bit_one)
open CountedDiskPrincipalNormalizedRoots (normalizedRoots normalized_entry normalized_length)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (canonicalCoefficients canonical_coefficient_at)
open RHContourCompact (test inside size mask_at read)
open RHContourDiskCount (point disk)
open RHContourDiskCover (row hit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rows (J : PTm n) := succ (two*(J+num 8))
def packet (J R j : PTm n) := normalizedRoots R (length R) (point J j)

ipra_subst rows
ipra_subst packet

def cells : PTm 3 :=
  inst2 (sgB mask) (var 0) (packet (fstT (var 2)) (sndT (var 2)) (var 1))

theorem cells_at (J R i j : PTm n) :
    Γ ⊢[PRAAx] inst3 cells i j (pairT J R) ≐ inst2 (sgB mask) i (packet J R j) := by
  simp only [cells,inst3,subst_inst2,subst_packet,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  exact congrInst2 _ (.eqRefl _) (by ipra_congr! with [fst_pair J R,snd_pair J R])

theorem column (J R j : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB cells) j (pairT (length R) (pairT J R)) ≐ disk R (point J j) := by
  refine (pB_at _ _ _ _).eqTrans (.eqTrans ?_ (filtered_length mask (packet J R j)).eqSymm)
  refine .eqTrans ?_ (congrAp2 (sumF (sgB mask)) (normalized_length R (length R) (point J j)).eqSymm
    (.eqRefl (packet J R j)))
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  rw [shift_pairT,shift_pairT,inst2_colB]
  simp only [Syn.shift,subst_packet]
  exact (congrInst3 cells (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans (cells_at _ _ _ _)

def terms := sgB RHContourCompact.mask

theorem zone_at (J R i : PTm n) :
    Γ ⊢[PRAAx] inst2 terms i (pairT J R) ≐ sg (inside J (entry R i)) := by
  rw [terms,inst2_sgB]
  exact Common.congrSg (mask_at _ _ _)

theorem credit (J R i : PTm n) (hc : Γ ⊢[PRAAx] canonicalCoefficients R)
    (hi : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] le (inst2 (rflBody terms) i (pairT (length R) (pairT J R)))
      (inst2 (oB cells) i (pairT (rows J) (pairT J R))) := by
  let v := monus (length R) (succ i)
  let r := entry R v
  let j := row J r
  have can := canonical_coefficient_at R v hc (Common.monus_succ_lt _ _ hi)
  rw [inst2_rflBody]
  refine le_congr ((congrInst2 terms (congrMonus (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)).eqTrans
    (zone_at J R v)).eqSymm (oB_at cells i (rows J) (pairT J R)).eqSymm ?_
  ipra_rcases Foundations.BoundedSyntax.bit_cases test ![J,r] as hz | h1 with [can,hi]
  · exact le_congr ((Common.congrSg hz).eqTrans sg_zero).eqSymm (.eqRefl _) (zero_le _)
  ipra_rcases hit J r can ((read _ _).iffMp h1) as ⟨idx,near⟩
  have range : _ ⊢[PRAAx] lt j (rows J) := Common.succ_le_succ idx
  refine le_trans ?_ (sum_term_le _ range)
  rw [inst2_rowB]
  refine le_congr ((Common.congrSg h1).eqTrans (sg_succ zero)).eqSymm
    ((congrInst3 cells (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans (cells_at J R i j)).eqSymm ?_
  rw [inst2_sgB,mask_entry]
  have eq := normalized_entry R (length R) (point J j) i hi
  have b := (inside_bit_one _).iffMpr (bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) near)
  exact le_congr (.eqRefl _) ((Common.congrSg b).eqTrans (sg_succ zero)).eqSymm (le_refl one)

theorem total (J R M : PTm n) (hc : Γ ⊢[PRAAx] canonicalCoefficients R)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (rows J)) ⟶
      le (disk (Syn.shift R) (point (Syn.shift J) (var 0))) (Syn.shift M))) :
    Γ ⊢[PRAAx] le (size J R) (rows J*M) := by
  refine le_congr (sum_reflect terms (length R) (pairT J R)).eqSymm (.eqRefl _) ?_
  refine le_trans (sum_le_params _ (oB cells) _ (pairT (rows J) (pairT J R)) _ ?_) ?_
  · ipra_enter [hi] with [hc]
    exact credit _ _ _ hc hi
  refine le_congr (fubini cells (length R) (rows J) (pairT J R)).eqSymm (.eqRefl _) ?_
  refine sum_le_uniform_bound _ (.allI (.impI ?_))
  rw [shift_pairT,shift_pairT]
  simp only [Syn.shift,Foundations.SequenceComposition.subst_length]
  exact le_congr (column _ _ _).eqSymm (.eqRefl _) (h.allOpen.wk.impE Prf.hyp0)

theorem size_append (J A B : PTm n) :
    Γ ⊢[PRAAx] size J (append A B) ≐ size J A + size J B := by
  refine (SumTactics.sum_split_of_eq terms (x := pairT J (append A B)) (append_length A B)).eqTrans ?_
  refine congrAdd (sum_congr_bounded terms terms _ (pairT J A) (length A) ?_)
    (sum_congr_bounded (offB terms) terms _ (pairT J B) (length B) ?_)
  · ipra_enter [hi]
    refine (zone_at _ _ _).eqTrans (.eqTrans ?_ (zone_at _ _ _).eqSymm)
    exact Common.congrSg (by ipra_congr! with [append_left (b := Syn.shift B) hi])
  · ipra_enter [hi]
    refine (inst2_offB_pair _ _ _ _).eqTrans ((zone_at _ _ _).eqTrans (.eqTrans ?_ (zone_at _ _ _).eqSymm))
    exact Common.congrSg (by ipra_congr! with [append_right (a := Syn.shift A) hi])

#print axioms column
#print axioms credit
#print axioms total
#print axioms size_append

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourDiskSum
