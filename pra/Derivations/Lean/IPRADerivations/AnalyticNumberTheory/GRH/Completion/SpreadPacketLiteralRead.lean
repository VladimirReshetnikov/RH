import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketLiteralAddress

/-! Read the sample labels through the actual selection function, including response translation, support and group tables. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianScalarColumnSelection (cell_congr)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (qmul)
open TerminalThetaPolynomial (response support group)
open TerminalGeneratorProjection (target subst_target)
open TerminalLatticeSample (get selected matrix matrix_at response_at subst_get subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem read_label (W m i Y V Z H K r t j : PTm n)
    (e : Γ ⊢[PRAAx] Y ≐ matrix W V H K)
    (hr : Γ ⊢[PRAAx] lt r H) (ht : Γ ⊢[PRAAx] lt t K)
    (u : Γ ⊢[PRAAx] cell V r t ≐ j)
    (a : Γ ⊢[PRAAx] target (get W j) m i ≐ Z) :
    Γ ⊢[PRAAx] target (cell Y r t) m i ≐ Z := by
  have h := (cell_congr e (.eqRefl r) (.eqRefl t)).eqTrans (matrix_at W V H K r t hr ht)
  ipra_rw [h,u] using [subst_target,subst_get]
  exact a

variable (W m i K G X z o a A c j : PTm n) (e : Γ ⊢[PRAAx] labels W m i z o a A)
include e

theorem support_at (r : PTm n) (hr : Γ ⊢[PRAAx] lt r X) :
    let Y := selected W (program K G X z o a c j) K G X
    Γ ⊢[PRAAx] target (cell (support Y) r zero) m i ≐ delta zero r := by
  intro Y
  have h : Γ ⊢[PRAAx] support (program K G X z o a c j) ≐ needle X z o :=
    (snd_pair _ _).fstE
  exact read_label _ _ _ _ _ _ _ _ _ _ _ (support_eq W _ K G X) hr (le_refl one)
    ((cell_congr h (.eqRefl _) (.eqRefl _)).eqTrans (needle_at _ _ _ _ hr))
    (switch _ _ _ _ _ _ _ _ _ e)

theorem group_at (g : PTm n) (hg : Γ ⊢[PRAAx] lt g G) :
    let Y := selected W (program K G X z o a c j) K G X
    Γ ⊢[PRAAx] target (cell (group Y) g zero) m i ≐ delta zero g := by
  intro Y
  have h : Γ ⊢[PRAAx] group (program K G X z o a c j) ≐ needle G z o :=
    (snd_pair _ _).sndE
  exact read_label _ _ _ _ _ _ _ _ _ _ _ (group_eq W _ K G X) hg (le_refl one)
    ((cell_congr h (.eqRefl _) (.eqRefl _)).eqTrans (needle_at _ _ _ _ hg))
    (switch _ _ _ _ _ _ _ _ _ e)

theorem response_value (g r t : PTm n) (hg : Γ ⊢[PRAAx] lt g G)
    (hr : Γ ⊢[PRAAx] lt r X) (ht : Γ ⊢[PRAAx] lt t K) :
    let Y := selected W (program K G X z o a c j) K G X
    Γ ⊢[PRAAx] target (cell (response Y g) r t) m i ≐
      qmul (naturalPoint A) (delta (K*c+t) j) :=
  read_label _ _ _ _ _ _ _ _ _ _ _ (response_at W _ K G X g hg) hr ht
    ((cell_congr (response_row K G X z o a c j g hg) (.eqRefl _) (.eqRefl _)).eqTrans
      (row_at _ _ _ _ _ _ _ _ hr ht))
    (amplitude _ _ _ _ _ _ _ _ _ e)

#print axioms read_label
#print axioms support_at
#print axioms group_at
#print axioms response_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral
