import IPRADerivations.Algebra.FiniteSeries.TowerKernelJet
import IPRADerivations.Algebra.FiniteSeries.CutBelow
import IPRADerivations.Algebra.FiniteSeries.WordResidual

/-! # The residual of the tower packet for jets with a zero initial segment and for words

`tower_residual_jet`: if two jets over the tower packet
`𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU₀)` have the same residue jet and both vanish
below `b`, the quotient by `X^I` can be taken to vanish below `b` as well
(`towerResidualJet`, the cofactor jet cut below `b`).

`tower_word_residual`: the same for a jet supported on the word positions and
a table of word coefficients: the quotient is again the table of a low word
(`towerWordResidual`). This is `packet_word_residual` with a residue field of
any degree; the monic polynomial `f₀` enters through its coefficient sequence
modulo `q`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The cofactor jet with its entries below `b` replaced by zero. -/
def towerResidualJet (p q F R S S₂ N A a I E G V M P Q b : PTm n) :=
  cutBelow q F M (towerCofactorJet p q F R S S₂ N A a I E G V M P Q) b

/-- Two jets with the same residue jet, both zero below `b`, differ by `X^I` times a
jet that is zero below `b`. -/
theorem tower_residual_jet (p q F G N A D I E a S T U0 V S₂ M P Q b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))))
    (inv : Γ ⊢[PRAAx] coeffMul q F
      (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S U0 V ≐
        coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S)
    (same : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) M
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) P ≐
        jetMap (composeBody projectBody packedEvalBody) M
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) Q)
    (norm : Γ ⊢[PRAAx] jetAdd q F M (jetZero q F M) P ≐ P)
    (hP : Γ ⊢[PRAAx] jetVanish q F M P b) (hQ : Γ ⊢[PRAAx] jetVanish q F M Q b) :
    Γ ⊢[PRAAx]
      jetVanish q F M (towerResidualJet p q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S S₂ N A a I E G V M P Q b) b ⋏
      (P ≐ jetAdd q F M Q
        (jetAct q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S M
          (coeffPower q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S
          (packedEval q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S (basis q F one) (succ a) A) I)
          (towerResidualJet p q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S S₂ N A a I E G V M P Q b))) := by
  have eq := tower_kernel_jet_monic p q F G N A D I E a S T U0 V S₂ M P Q
    hp hq hd hpred hF hFD size hG hGI hIE haN lead high inv same
  exact .andI (cut_below_vanish _ _ _ _ _)
    (cut_below_equation _ _ _ _ _ _ _ _ _ _ hP hQ (norm.eqSymm.eqTrans eq))

/-- The word whose table is the quotient by `X^I`. -/
def towerWordResidual (p q F R S S₂ N A a I E G V d L P Q : PTm n) :=
  wordProjection d L
    (towerResidualJet p q F R S S₂ N A a I E G V (wordLength d L) P Q (wordBlock d L * two))

/-- The residual of a jet on the word positions against the table of a low word. -/
theorem tower_word_residual (p q F G N A D I E a S T U0 V S₂ d L P B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))))
    (inv : Γ ⊢[PRAAx] coeffMul q F
      (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S U0 V ≐
        coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) P)
    (low : Γ ⊢[PRAAx] jetVanish q F (wordLength d L) P (wordBlock d L * two))
    (norm : Γ ⊢[PRAAx] jetAdd q F (wordLength d L) (jetZero q F (wordLength d L)) P ≐ P)
    (other : Γ ⊢[PRAAx] wordLow d L q F B two)
    (same : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L)
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) P ≐
        jetMap (composeBody projectBody packedEvalBody) (wordLength d L)
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) (wordTable d L q F B)) :
    Γ ⊢[PRAAx]
      wordLow d L q F
        (towerWordResidual p q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S S₂ N A a I E G V d L P (wordTable d L q F B)) two ⋏
      (P ≐ jetAdd q F (wordLength d L) (wordTable d L q F B)
        (jetAct q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S (wordLength d L)
          (coeffPower q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S
          (packedEval q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S (basis q F one) (succ a) A) I)
          (wordTable d L q F
            (towerWordResidual p q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S S₂ N A a I E G V d L P (wordTable d L q F B))))) := by
  have eq := tower_residual_jet p q F G N A D I E a S T U0 V S₂ (wordLength d L) P (wordTable d L q F B)
    (wordBlock d L * two) hp hq hd hpred hF hFD size hG hGI hIE haN lead high inv same norm low
    (word_table_vanish _ _ _ _ _ _ other)
  exact .andI (word_projection_low _ _ _ _ _ _ eq.andE₁)
    (word_residual_equation _ _ _ _ _ _ _ _ _ _ supp (word_table_support _ _ _ _ _) eq.andE₂)

#print axioms tower_residual_jet
#print axioms tower_word_residual

end LeanProofs.IPRA.Algebra.FiniteSeries
