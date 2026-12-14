import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingMultiplicity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceReadout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationValue

/-! The source row of natural multiplicities evaluates to the sum of the lifted monomials.
Only actual terms need the degree test, even when the grid extends past the radix window. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open LiftDual (projected projected_word)
open MinorSubst (degreeWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multiplicityValues (p F S H d U P B X : PTm n) :=
  Fm.all (lt (var 0) (count (Syn.shift P)) ⟶
    vector (Syn.shift B) (var 0) ≐ SlotEvaluation.term (Syn.shift p) (Syn.shift F)
      (Syn.shift S) (Syn.shift H) (Syn.shift X) (succ (Syn.shift d)) (Syn.shift U)
      (exponent (Syn.shift P) (var 0)))
ipra_subst multiplicityValues [Syn.subst_shift,Syn.shift_subst,subst_count,subst_vector,
  SlotEvaluation.subst_term,subst_exponent]

def multiplicityRow (R : PTm 3) (P J t x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    inst3 R (var 0) (Syn.shift t) (Syn.shift x) ≐ multiplicity (Syn.shift P) (Syn.shift J) (var 0))
ipra_subst multiplicityRow [Syn.subst_shift,Syn.shift_subst,subst_inst3,subst_multiplicity]

theorem read_label_coordinate (p F S H d U : PTm 1) (R : PTm 3) (x t X j l : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordinateBody (readWeight d U R) (readImage p F S H d U)) j
      (pairT (pairT (pairT x t) X) l) ≐
    projected (inst1 d x) (inst1 U x) j (inst3 R j t x) *
      entry (SlotEvaluation.term (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) X
        (succ (inst1 d x)) (inst1 U x) j) l :=
  (coordinate_body_at _ _ _ _ _).eqTrans (congrMul (read_weight_at _ _ _ _ _ _ _)
    (entry_congr (read_image_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)))

private theorem inst3_unit (j t x : PTm n) : inst3 one j t x = one := by simp [inst3,one]

theorem sum_source_multiplicity (p F S H d U : PTm 1) (R : PTm 3) (J x t P B X l : PTm n)
    (hJ : Γ ⊢[PRAAx] le (pw (succ (inst1 d x)) (inst1 U x)) J)
    (hpure : Γ ⊢[PRAAx] homogeneous (inst1 d x) (inst1 U x) P (inst1 d x))
    (lengths : Γ ⊢[PRAAx] count B ≐ count P)
    (values : Γ ⊢[PRAAx] multiplicityValues (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x)
      (inst1 d x) (inst1 U x) P B X)
    (row : Γ ⊢[PRAAx] multiplicityRow R P J t x) :
    Γ ⊢[PRAAx] ap2 (sumF (coordinateBody (readWeight d U R) (readImage p F S H d U))) J
      (pairT (pairT (pairT x t) X) l) ≐
      ap2 (sumF (coordinateBody weights vectors)) (count B) (pairT (pairT B one) l) := by
  ipra_rw [lengths]
  refine sum_multiplicity _ (coordinateBody (readWeight d U one) (readImage p F S H d U)) _
    P J _ (pairT (pairT (pairT x t) X) l) _ (exponent_range _ _ _ _ _ hpure hJ) ?_ ?_
  · ipra_enter [hj]
    have mult := row.allOpen.wk.impE hj
    ipra_rw [read_label_coordinate,read_label_coordinate]
    unfold projected
    ipra_rw [mult]
    rw [inst3_unit]
    simp only [Syn.shift]
    ipra_ring
  · ipra_enter [hi] with [hpure] using [subst_count,subst_homogeneous,subst_exponent,subst_inst1]
    have word := word_at _ _ _ _ _ hpure hi
    have value := values.allOpen.wk.impE hi
    ipra_rw [read_label_coordinate,projected_word _ _ _ _ word,coordinate_at,pw_base_one]
    rw [inst3_unit]
    simp only [Syn.shift,subst_inst1] at value
    exact congrMul (.eqRefl one) (entry_congr value.eqSymm (.eqRefl _))

theorem read_multiplicity (p F S H d U : PTm 1) (R : PTm 3) (J x t P B X : PTm n)
    (hJ : Γ ⊢[PRAAx] le (pw (succ (inst1 d x)) (inst1 U x)) J)
    (hpure : Γ ⊢[PRAAx] homogeneous (inst1 d x) (inst1 U x) P (inst1 d x))
    (lengths : Γ ⊢[PRAAx] count B ≐ count P)
    (values : Γ ⊢[PRAAx] multiplicityValues (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x)
      (inst1 d x) (inst1 U x) P B X)
    (row : Γ ⊢[PRAAx] multiplicityRow R P J t x) :
    Γ ⊢[PRAAx] readSource p F S H d U R J x t X ≐
      eval (pw (inst1 p x) (succ (inst1 H x))) (inst1 F x) B one := by
  refine packed_vectors_eq_of_entries (inst1 F x) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hJ,hpure,lengths,values,row] using [subst_inst1,pw,subst_homogeneous,
    subst_count,subst_multiplicityValues,subst_multiplicityRow,subst_readSource,subst_eval]
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans
    (Prf.eqTrans ?_ (weighted_vector_at _ _ _ _ _ _ _ hl).eqSymm)
  refine congrAp2 remF ?_ (.eqRefl _)
  exact sum_source_multiplicity _ _ _ _ _ _ _ _ _ _ _ _ _ _ hJ hpure lengths values row

#print axioms sum_source_multiplicity
#print axioms read_label_coordinate
#print axioms read_multiplicity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
