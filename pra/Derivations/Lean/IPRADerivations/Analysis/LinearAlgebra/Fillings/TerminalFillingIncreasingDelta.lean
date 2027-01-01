import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingDecodedDelta

/-! # Identity minors on a list of increasing fillings

The list may use any enumeration. The diagonal needs only increasing
selectors. Off the diagonal a single differing entry suffices. When
active source columns are copied to a larger diagram, the source
decoder supplies this witness even if some target columns are new. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingDiagramRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (entriesEqual subst_entriesEqual entries_at)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingIdentityMinor (identity_minor_one identity_minor_zero)
open TerminalFillingProductAction (height subst_height retainedFillingCount)
open TerminalRowIncreasing (increasingRows subst_increasingRows)
open TerminalWeylCoefficientSplit (identityFilling subst_identityFilling identity_filling_body_at)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalHorner (qzero)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalProductAlgebra (product_one_of_terms product_zero_at)
open GaussianRationalSyntheticDivision (qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def increasingFilling (D P d : PTm n) := Fm.all (lt (var 0) (Syn.shift d) ⟶
  increasingRows (entry (Syn.shift P) (var 0)) (height (entry (Syn.shift D) (var 0))))

def differentAt (D P Q d k l : PTm n) :=
  lt k d ⋏ lt l (height (entry D k)) ⋏ neg (entry (entry P k) l ≐ entry (entry Q k) l)

ipra_subst increasingFilling [subst_increasingRows,subst_height,subst_entry]
ipra_subst differentAt [subst_height,subst_entry]

theorem increasing_filling_column {D P d k : PTm n} (hp : Γ ⊢[PRAAx] increasingFilling D P d)
    (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] increasingRows (entry P k) (height (entry D k)) := by
  ipra_elim hp at k with [hk] using [increasingFilling,subst_increasingRows,subst_height,subst_entry]

theorem decoded_increasing_filling {D d i : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] increasingFilling D (decodedFilling D d i) d := by
  unfold increasingFilling
  ipra_enter [hk] with [hi] using [subst_decodedFilling,TerminalFillingProductAction.subst_retainedFillingCount]
  exact decoded_increasing _ _ _ _ hi hk

theorem identity_filling_one {D P d : PTm n} (hp : Γ ⊢[PRAAx] increasingFilling D P d) :
    Γ ⊢[PRAAx] identityFilling P P (diagramHeights D d) d ≐ qone := by
  refine product_one_of_terms _ _ _ ?_
  ipra_enter [hk] with [hp] using [subst_increasingFilling,subst_diagramHeights]
  refine (identity_filling_body_at _ _ _ _).eqTrans ?_
  ipra_rw [height_at _ _ _ hk]
  exact identity_minor_one _ _ _ (increasing_filling_column hp hk) (.allI (.impI (.eqRefl _)))

theorem identity_filling_zero {D P Q d k l : PTm n}
    (hp : Γ ⊢[PRAAx] increasingFilling D P d) (hq : Γ ⊢[PRAAx] increasingFilling D Q d)
    (diff : Γ ⊢[PRAAx] differentAt D P Q d k l) :
    Γ ⊢[PRAAx] identityFilling P Q (diagramHeights D d) d ≐ qzero := by
  unfold differentAt at diff
  ipra_rcases diff as ⟨hk,hl,ne⟩
  refine product_zero_at _ _ _ _ hk ((identity_filling_body_at _ _ _ _).eqTrans ?_)
  ipra_rw [height_at D d k hk]
  exact identity_minor_zero _ _ _ l (increasing_filling_column hp hk)
    (increasing_filling_column hq hk) hl ne

theorem filling_identity_delta {D P Q d i j k l : PTm n}
    (hp : Γ ⊢[PRAAx] increasingFilling D P d) (hq : Γ ⊢[PRAAx] increasingFilling D Q d)
    (same : Γ ⊢[PRAAx] i ≐ j ⟶ P ≐ Q)
    (diff : Γ ⊢[PRAAx] neg (i ≐ j) ⟶ differentAt D P Q d k l) :
    Γ ⊢[PRAAx] identityFilling P Q (diagramHeights D d) d ≐ delta i j := by
  ipra_cases (eq_or_ne i j) as [eq,ne] with [hp,hq,same,diff]
  · refine Prf.eqTrans ?_ (delta_equal i j eq).eqSymm
    ipra_rw [← same.impE eq] using [subst_identityFilling]
    exact identity_filling_one hp
  · exact (identity_filling_zero hp hq (diff.impE ne)).eqTrans (delta_unequal i j ne).eqSymm

theorem list_identity_delta (L D d i j k l : PTm n)
    (hp : Γ ⊢[PRAAx] increasingFilling D (entry L i) d)
    (hq : Γ ⊢[PRAAx] increasingFilling D (entry L j) d)
    (diff : Γ ⊢[PRAAx] neg (i ≐ j) ⟶ differentAt D (entry L i) (entry L j) d k l) :
    Γ ⊢[PRAAx] identityFilling (entry L i) (entry L j) (diagramHeights D d) d ≐ delta i j :=
  filling_identity_delta hp hq (.impI (entry_congr (.eqRefl _) Prf.hyp0)) diff

/-- A source selector is copied as a prefix of the target selector.
Zero-height columns have no entries to preserve. -/
def copiesColumns (g : PTm 2) (x A a D d R P : PTm n) :=
  let k : PTm (n+1) := var 0
  let t := inst2 g k (Syn.shift x)
  let h := height (entry (Syn.shift A) k)
  Fm.all (lt k (Syn.shift a) ⋏ le one h ⟶ lt t (Syn.shift d) ⋏
    le h (height (entry (Syn.shift D) t)) ⋏ entriesEqual (entry (Syn.shift R) k) (entry (Syn.shift P) t) h)

ipra_subst copiesColumns [subst_inst2,subst_height,subst_entry,subst_entriesEqual]

variable {g : PTm 2} {x A a D d R P S Q k l : PTm n}

theorem copied_column (cp : Γ ⊢[PRAAx] copiesColumns g x A a D d R P)
    (hk : Γ ⊢[PRAAx] lt k a) (hl : Γ ⊢[PRAAx] lt l (height (entry A k))) :
    let t := inst2 g k x
    Γ ⊢[PRAAx] lt t d ⋏ lt l (height (entry D t)) ⋏ entry (entry R k) l ≐ entry (entry P t) l := by
  intro t
  have active := hk.andI (le_trans (Common.one_le_succ l) hl)
  have copy : Γ ⊢[PRAAx] lt t d ⋏ le (height (entry A k)) (height (entry D t)) ⋏
      entriesEqual (entry R k) (entry P t) (height (entry A k)) := by
    ipra_elim cp at k with [active] using [copiesColumns,subst_inst2,subst_height,subst_entry,subst_entriesEqual]
  exact .andI copy.andE₁ (.andI (le_trans hl copy.andE₂.andE₁) (entries_at _ _ _ _ copy.andE₂.andE₂ hl))

theorem copied_mismatch (cp : Γ ⊢[PRAAx] copiesColumns g x A a D d R P)
    (cq : Γ ⊢[PRAAx] copiesColumns g x A a D d S Q)
    (diff : Γ ⊢[PRAAx] differentAt A R S a k l) :
    Γ ⊢[PRAAx] differentAt D P Q d (inst2 g k x) l := by
  unfold differentAt at diff
  ipra_rcases diff as ⟨hk,hl,ne⟩
  ipra_rcases copied_column cp hk hl as ⟨ht,height,left⟩
  have right := (copied_column cq hk hl).andE₂.andE₂
  exact .andI ht (.andI height (.impI (ne.wk.impE (left.wk.eqTrans (Prf.hyp0.eqTrans right.wk.eqSymm)))))

/-- The source ordinal supplies the witness, independently of the
dimension, the enumeration and the new columns of the target. -/
theorem copied_identity_delta {L i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount A a))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount A a))
    (hp : Γ ⊢[PRAAx] increasingFilling D (entry L i) d)
    (hq : Γ ⊢[PRAAx] increasingFilling D (entry L j) d)
    (cp : Γ ⊢[PRAAx] copiesColumns g x A a D d (decodedFilling A a i) (entry L i))
    (cq : Γ ⊢[PRAAx] copiesColumns g x A a D d (decodedFilling A a j) (entry L j)) :
    Γ ⊢[PRAAx] identityFilling (entry L i) (entry L j) (diagramHeights D d) d ≐ delta i j :=
  list_identity_delta L D d i j (inst2 g (differingColumn A a i j) x) (differingPosition A a i j)
    hp hq (.impI (copied_mismatch cp.wk cq.wk (decoded_mismatch A a i j hi.wk hj.wk Prf.hyp0)))

#print axioms subst_increasingFilling
#print axioms subst_differentAt
#print axioms subst_copiesColumns
#print axioms increasing_filling_column
#print axioms decoded_increasing_filling
#print axioms identity_filling_one
#print axioms identity_filling_zero
#print axioms filling_identity_delta
#print axioms list_identity_delta
#print axioms copied_column
#print axioms copied_mismatch
#print axioms copied_identity_delta

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingDiagramRows
