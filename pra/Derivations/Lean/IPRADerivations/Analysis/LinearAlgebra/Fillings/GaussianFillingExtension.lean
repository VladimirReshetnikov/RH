import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingAlignment
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingIncreasingDelta
import IPRADerivations.Foundations.GuardedTotalization

/-! # Embedding the retained fillings of a smaller diagram

Prepend B initial selectors to each block, shifting the existing
selectors to the right. Only empty columns may be lost. The extension
is computed once for every retained source ordinal, even if the target
uses a different radix or has more retained fillings. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_one_iff lt_bit_zero_of_le)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (subst_entriesEqual)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianInitialSelectors (initialRows subst_initialRows initial_at initial_in)
open TerminalFillingDiagramRows (diagramHeights diagramRowValid subst_diagramRowValid diagram_row_at
  decodedFilling subst_decodedFilling decoded_valid decoded_increasing_filling
  increasingFilling subst_increasingFilling increasing_filling_column
  copiesColumns subst_copiesColumns copied_identity_delta)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at)
open TerminalFillingProductAction (height subst_height dimension subst_dimension fillingValid
  retainedFillingCount subst_retainedFillingCount)
open TerminalRowIncreasing (increasingRows increasingFrom subst_increasingRows)
open TerminalWeylCoefficientSplit (identityFilling)
open GaussianRationalFiberVandermonde (delta)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E P M W B d i j t : PTm n}

def offset : PTm 2 := var 0 + var 1

private def selector (E P W B t : PTm n) :=
  sel (ltBit (rem t W) B) (initialRows (height (entry E t))) (entry P (monus t B))

ipra_subst selector [sel,subst_ltBit,rem,subst_ap2,subst_initialRows,subst_height,subst_entry]

private def selectorBody : PTm 2 :=
  let z := var 1
  selector (fstT z) (fstT (sndT z)) (fstT (sndT (sndT z))) (sndT (sndT (sndT z))) (var 0)

def extend (E P d W B : PTm n) := sequence selectorBody d (pairT E (pairT P (pairT W B)))

ipra_subst extend

private theorem selector_at (E P W B : PTm n) (ht : Γ ⊢[PRAAx] lt t d) :
    Γ ⊢[PRAAx] entry (extend E P d W B) t ≐ selector E P W B t := by
  ipra_seq ht [selectorBody,subst_selector]

theorem initial_column (E P : PTm n) (ht : Γ ⊢[PRAAx] lt t d)
    (front : Γ ⊢[PRAAx] lt (rem t W) B) :
    Γ ⊢[PRAAx] entry (extend E P d W B) t ≐ initialRows (height (entry E t)) :=
  (selector_at E P W B ht).eqTrans (sel_one ((lt_bit_one_iff _ _).iffMpr front))

theorem shifted_column (E P : PTm n) (ht : Γ ⊢[PRAAx] lt t d)
    (copy : Γ ⊢[PRAAx] le B (rem t W)) :
    Γ ⊢[PRAAx] entry (extend E P d W B) t ≐ entry P (monus t B) :=
  (selector_at E P W B ht).eqTrans (sel_zero (lt_bit_zero_of_le copy))

theorem initial_increasing (h : PTm n) :
    Γ ⊢[PRAAx] increasingRows (initialRows h) h := by
  unfold increasingRows increasingFrom
  ipra_enter [hj,hi] using [subst_initialRows,subst_entry]
  exact lt_congr (initial_at _ _ (lt_of_lt_of_le hi (le_of_lt hj))).eqSymm
    (initial_at _ _ hj).eqSymm hi

private theorem enlarge {h u v : PTm n} (s : Γ ⊢[PRAAx] selectionIn P h u)
    (uv : Γ ⊢[PRAAx] le u v) : Γ ⊢[PRAAx] selectionIn P h v := by
  unfold selectionIn
  ipra_enter [hi] with [s,uv] using [subst_selectionIn,subst_entry]
  exact lt_of_lt_of_le (selection_in_at s hi) uv

theorem extend_column (align : Γ ⊢[PRAAx] aligned D E M W B)
    (fit : Γ ⊢[PRAAx] fits E (M*W)) (valid : Γ ⊢[PRAAx] diagramRowValid D P (M*W))
    (inc : Γ ⊢[PRAAx] increasingFilling D P (M*W)) (ht : Γ ⊢[PRAAx] lt t (M*W)) :
    let Q := entry (extend E P (M*W) W B) t
    let h := height (entry E t)
    Γ ⊢[PRAAx] selectionIn Q h (dimension (entry E t)) ⋏ increasingRows Q h := by
  dsimp only
  ipra_cases (lt_or_le (rem t W) B) as [front,copy] with [align,fit,valid,inc,ht]
  · ipra_rw [initial_column E P ht front] using [subst_selectionIn,subst_increasingRows]
    exact .andI (initial_in _ _ (fits_at fit ht)) (initial_increasing _)
  · have src := backward align ht copy
    ipra_rw [shifted_column E P ht copy,← src.andE₂.andE₁] using [subst_selectionIn,subst_increasingRows]
    exact .andI (enlarge (diagram_row_at _ _ _ _ valid src.andE₁) src.andE₂.andE₂)
      (increasing_filling_column inc src.andE₁)

theorem extend_valid (align : Γ ⊢[PRAAx] aligned D E M W B)
    (fit : Γ ⊢[PRAAx] fits E (M*W)) (valid : Γ ⊢[PRAAx] diagramRowValid D P (M*W))
    (inc : Γ ⊢[PRAAx] increasingFilling D P (M*W)) :
    let Q := extend E P (M*W) W B
    Γ ⊢[PRAAx] diagramRowValid E Q (M*W) ⋏ increasingFilling E Q (M*W) := by
  intro Q
  unfold diagramRowValid increasingFilling
  refine .andI ?_ ?_ <;>
    ipra_enter [ht] with [align,fit,valid,inc] using [Q,subst_extend,subst_aligned,subst_fits,
      subst_diagramRowValid,subst_increasingFilling,subst_increasingRows,subst_selectionIn,subst_height,
      subst_dimension,subst_entry]
  · exact (extend_column align fit valid inc ht).andE₁
  · exact (extend_column align fit valid inc ht).andE₂

theorem extend_copies (P : PTm n) (align : Γ ⊢[PRAAx] aligned D E M W B) :
    Γ ⊢[PRAAx] copiesColumns offset B D (M*W) E (M*W) P (extend E P (M*W) W B) := by
  unfold copiesColumns
  ipra_enter [active] with [align] using [subst_aligned,subst_extend,subst_height,subst_entry,
    subst_entriesEqual,offset,inst2]
  ipra_scope k sh Δ shifting [P,E,B]
  have fw := forward align active.andE₁ active.andE₂
  have copied := (shifted_column E' P' fw.andE₁ fw.andE₂.andE₁).eqTrans
    (entry_congr (.eqRefl _) (add_monus k B'))
  refine .andI fw.andE₁ (.andI (le_congr (.eqRefl _) fw.andE₂.andE₂.andE₁ (le_refl _)) ?_)
  ipra_rw [copied] using [subst_entriesEqual]
  exact .allI (.impI (.eqRefl _))

private def embeddedBody : PTm 2 :=
  let D := fstT (var 1)
  let z := sndT (var 1)
  let E := fstT z
  let d := fstT (sndT z)
  extend E (decodedFilling D d (var 0)) d (fstT (sndT (sndT z))) (sndT (sndT (sndT z)))

def embedded (D E M W B : PTm n) :=
  sequence embeddedBody (retainedFillingCount D (M*W)) (pairT D (pairT E (pairT (M*W) (pairT W B))))

ipra_subst embedded [subst_retainedFillingCount]

theorem embedded_entry (E B : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D (M*W))) :
    Γ ⊢[PRAAx] entry (embedded D E M W B) i ≐
      extend E (decodedFilling D (M*W) i) (M*W) W B := by
  ipra_seq hi [embeddedBody,subst_extend,subst_decodedFilling]

theorem embedded_at (hd : Γ ⊢[PRAAx] fillingValid D (M*W)) (fit : Γ ⊢[PRAAx] fits E (M*W))
    (align : Γ ⊢[PRAAx] aligned D E M W B)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D (M*W))) :
    let d := M*W
    let Q := entry (embedded D E M W B) i
    Γ ⊢[PRAAx] diagramRowValid E Q d ⋏ increasingFilling E Q d ⋏
      copiesColumns offset B D d E d (decodedFilling D d i) Q := by
  dsimp only
  ipra_rw [embedded_entry E B hi] using [subst_diagramRowValid,subst_increasingFilling,subst_copiesColumns]
  have both := extend_valid align fit (decoded_valid _ _ i hd) (decoded_increasing_filling hi)
  exact .andI both.andE₁ (.andI both.andE₂ (extend_copies _ align))

theorem embedded_delta (hd : Γ ⊢[PRAAx] fillingValid D (M*W)) (fit : Γ ⊢[PRAAx] fits E (M*W))
    (align : Γ ⊢[PRAAx] aligned D E M W B)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D (M*W)))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D (M*W))) :
    let Y := embedded D E M W B
    Γ ⊢[PRAAx] identityFilling (entry Y i) (entry Y j) (diagramHeights E (M*W)) (M*W) ≐ delta i j := by
  have p := (embedded_at hd fit align hi).andE₂
  have q := (embedded_at hd fit align hj).andE₂
  exact copied_identity_delta hi hj p.andE₁ q.andE₁ p.andE₂ q.andE₂

#print axioms subst_selector
#print axioms subst_extend
#print axioms subst_embedded
#print axioms selector_at
#print axioms initial_column
#print axioms shifted_column
#print axioms initial_increasing
#print axioms enlarge
#print axioms extend_column
#print axioms extend_valid
#print axioms extend_copies
#print axioms embedded_entry
#print axioms embedded_at
#print axioms embedded_delta

end LeanProofs.IPRA.Analysis.GaussianFillingExtension
