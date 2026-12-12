import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexMatched
import IPRADerivations.Foundations.SequenceEquality

/-! Two monic product remainders of coefficient width one are equal
as stored sequences if they agree on their scalar coefficients. Only
the actual constructed sequence programs enjoy this extensionality. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexCode

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequenceEquality (sequence_equal agree)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalMonicSplitProduct (productRemainder)
open RationalPolynomialConstantInjectionGaussianEmbedding
  (inject rowBody row_body_at injectedRow inject_lookup subst_inject)
open RationalPolynomialMonicHornerReductionGaussianEmbedding
  (remainder stage_succ advance)
open RationalPolynomialBuffersGaussianEmbedding (added)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cells (G H m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift G) (var 0) zero ≐ cell (Syn.shift H) (var 0) zero)

ipra_subst cells [subst_cell,Syn.subst_shift,Syn.shift_subst]

private theorem single (A B : PTm 2) (x y L : PTm n) (hL : Γ ⊢[PRAAx] L ≐ one)
    (e : Γ ⊢[PRAAx] entry (sequence A L x) zero ≐ entry (sequence B L y) zero) :
    Γ ⊢[PRAAx] sequence A L x ≐ sequence B L y := by
  have h : Γ ⊢[PRAAx] lt zero L := le_congr (.eqRefl one) hL.eqSymm (le_refl one)
  have t := (sequence_decode A (x := x) h).eqSymm.eqTrans (e.eqTrans (sequence_decode B (x := y) h))
  apply sequence_equal
  unfold agree
  ipra_enter [hi] with [t,hL]
  have z := le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) hL hi)) (zero_le _)
  ipra_rw [z]
  exact t

private theorem injected (G H C D m : PTm n)
    (e : Γ ⊢[PRAAx] cells (inject G C m zero zero) (inject H D m zero zero) m) :
    Γ ⊢[PRAAx] inject G C m zero zero ≐ inject H D m zero zero := by
  apply sequence_equal
  unfold agree
  unfold cells at e
  ipra_enter [hi] using [RationalPolynomialConstantInjectionGaussianEmbedding.subst_data]
  ipra_scope i sh Δ shifting [G,H,C,D,m]
  have t := e.allOpen.wk.impE hi
  simp only [Syn.shift,subst_inject,PTm.subst_zero] at t
  have a := inject_lookup (Γ := Δ) G' C' m' zero zero i hi
  have b := inject_lookup (Γ := Δ) H' D' m' zero zero i hi
  have v := (entry_congr a (.eqRefl zero)).eqSymm.eqTrans (t.eqTrans (entry_congr b (.eqRefl zero)))
  refine (row_body_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (row_body_at _ _ _ _ _ _).eqSymm)
  unfold injectedRow added at v ⊢
  exact single _ _ _ _ _ (congrSucc (zero_add zero)) v

private theorem ext (F G H m j k : PTm n)
    (h : Γ ⊢[PRAAx] cells (remainder F G m zero zero j) (remainder F H m zero zero k) m) :
    Γ ⊢[PRAAx] remainder F G m zero zero j ≐ remainder F H m zero zero k := by
  unfold remainder at h ⊢
  ipra_rw [stage_succ F G m zero zero j,stage_succ F H m zero zero k] at h using [subst_cells]
  ipra_rw [stage_succ F G m zero zero j,stage_succ F H m zero zero k]
  unfold advance at h ⊢
  ipra_rw [mul_zero (succ j),mul_zero (succ k)] at h using [subst_cells,subst_inject]
  ipra_rw [mul_zero (succ j),mul_zero (succ k)] using [subst_inject]
  exact injected _ _ _ _ _ h

theorem product (F G H J K m : PTm n)
    (h : Γ ⊢[PRAAx] cells (productRemainder F G H m) (productRemainder F J K m) m) :
    Γ ⊢[PRAAx] productRemainder F G H m ≐ productRemainder F J K m :=
  ext _ _ _ _ _ _ h

#print axioms product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexCode
