import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketLiteralEvaluate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketLiteralKey

/-! At the neutral group element the translated table of the compiled seed is exactly the rectangular scaled delta matrix. The index reconstruction uses the actual block size. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta subst_delta table_lookup)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (qmul subst_qmul)
open SpreadPacketAction (byClass class_at neutral neutral_at)
open SpreadTranslatedTable (translate)
open TerminalLatticeSample (packetProgram sampleKey program_at subst_selected)
open TerminalGeneratorCoordinate (subst_projected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reads (Z O H : PTm 1) (W m i y A : PTm n) :=
  labels W m i (inst1 Z y) (inst1 O y) (inst1 H y) A
ipra_subst reads

theorem at_cell (θ Z O H : PTm 1) (r : PTm 2) (W m i K G X y C d A t j : PTm n)
    (key : Γ ⊢[PRAAx] inst1 θ y ≐ sampleKey W m i K G X)
    (e : Γ ⊢[PRAAx] reads Z O H W m i y A)
    (ntrl : Γ ⊢[PRAAx] neutral r C y)
    (hk : Γ ⊢[PRAAx] le one K) (hg : Γ ⊢[PRAAx] le one G)
    (hx : Γ ⊢[PRAAx] le one X) (ht : Γ ⊢[PRAAx] lt t (K*C)) (hj : Γ ⊢[PRAAx] lt j d) :
    let S := packetProgram (byClass (seed θ Z O H) r) θ
    Γ ⊢[PRAAx] cell (translate S (K*C) d zero y) t j ≐ qmul (naturalPoint A) (delta t j) := by
  intro S
  have h := Common.pos_of_one_le hk
  have hq := Division.quo_lt_of_lt_mul h ht
  have hr := (div_mod_at (x := t) h).andE₂
  have eq := (class_at (seed θ Z O H) r (quo t K) j zero y (Γ := Γ)).eqTrans
    ((congrInst3 _ (neutral_at _ _ _ _ ntrl hq) (.eqRefl _) (.eqRefl _)).eqTrans
      (seed_at θ Z O H _ _ _ _ _ _ _ _ _ key))
  refine (table_lookup S _ _ _ _ _ ht hj).eqTrans
    ((program_at _ _ _ _ _ _ _ _ _ _ _ _ key).eqTrans ?_)
  ipra_rw [eq] using [subst_projected,subst_selected]
  refine (evaluate _ _ _ _ _ _ _ _ _ _ _ _ _ e hg hx hr).eqTrans ?_
  ipra_rw [(div_mod_at (x := t) h).andE₁.eqSymm] using [subst_qmul,subst_delta]

#print axioms at_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral
