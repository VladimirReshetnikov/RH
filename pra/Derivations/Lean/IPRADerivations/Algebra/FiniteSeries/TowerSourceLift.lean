import IPRADerivations.Algebra.FiniteSeries.TowerScalarUnit
import IPRADerivations.Algebra.FiniteSeries.SourceMap

/-! # The source jet of the tower packet as a perturbed source jet

The source jet of a routed network is `W · exp(P)`, a product of a word table
with the truncated exponential of an exponent jet `P` (`extendedSource`). When
the residue jet of `P` is that of the table of a low word `B`, the word
residual of the tower packet gives `P = B + X^I · Ew`, so

  `W · exp(B + X^I · Ew) = W · exp(P)`

with `Ew` a low word (`tower_source_lift`). For a residue field of degree one
this is the content of the network lift of the completion, which takes `B` to
be the coupling exponent. Here the residue field has any degree and
`X = f₀(Y)` is not the generator of the packet.

The exponential is `jetExponential p k … X d N · m` for arbitrary `k` and `m`;
only congruence in the exponent is used. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_exponential_congr (p k F R S X d N m : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] jetExponential p k F R S X d N A m ≐ jetExponential p k F R S X d N B m := by
  ipra_rw [h] using [subst_jetExponential]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

/-- The source jet with exponent `P` is the perturbed source jet: the exponent is the
table of the low word `B` plus `X^I` times the table of the word residual. -/
theorem tower_source_lift (p q F G N A D I E a S T U0 V S₂ d L P B W k m : PTm n)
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
      (jetMul q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S (wordLength d L) (wordTable d L q F W)
          (jetExponential p k F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S
            (packedEval q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S (basis q F one) (succ a) A) d (wordLength d L)
            (jetAdd q F (wordLength d L) (wordTable d L q F B)
              (jetAct q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S (wordLength d L)
                (coeffPower q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S
            (packedEval q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S (basis q F one) (succ a) A) I)
                (wordTable d L q F
                  (towerWordResidual p q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S S₂ N A a I E G V d L P (wordTable d L q F B))))) m) ≐
        jetMul q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S (wordLength d L) (wordTable d L q F W)
          (jetExponential p k F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S
            (packedEval q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S (basis q F one) (succ a) A) d (wordLength d L) P m)) := by
  have pair := tower_word_residual p q F G N A D I E a S T U0 V S₂ d L P B
    hp hq hd hpred hF hFD size hG hGI hIE haN lead high inv supp low norm other same
  exact .andI pair.andE₁ (jet_mul_congr _ _ _ _ _ (.eqRefl _)
    (jet_exponential_congr _ _ _ _ _ _ _ _ _ pair.andE₂.eqSymm))

/-- The same for the tower packet `(ℤ/q)[Y]/(f₀(Y)^D − p·u)` with a scalar unit `u`. -/
theorem tower_source_lift_scalar (p q F G N A D I E a S T u v S₂ d L P B W k m : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))))
    (huv : Γ ⊢[PRAAx] rem (u * v) q ≐ one)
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
        (towerWordResidual p q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S S₂ N A a I E G (coeffScale q F v (basis q F zero)) d L P (wordTable d L q F B)) two ⋏
      (jetMul q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S (wordLength d L) (wordTable d L q F W)
          (jetExponential p k F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S
            (packedEval q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S (basis q F one) (succ a) A) d (wordLength d L)
            (jetAdd q F (wordLength d L) (wordTable d L q F B)
              (jetAct q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S (wordLength d L)
                (coeffPower q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S
            (packedEval q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S (basis q F one) (succ a) A) I)
                (wordTable d L q F
                  (towerWordResidual p q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S S₂ N A a I E G (coeffScale q F v (basis q F zero)) d L P (wordTable d L q F B))))) m) ≐
        jetMul q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S (wordLength d L) (wordTable d L q F W)
          (jetExponential p k F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S
            (packedEval q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p (coeffScale q F u (basis q F zero))))) S (basis q F one) (succ a) A) d (wordLength d L) P m)) := by
  have pair := tower_word_residual_scalar p q F G N A D I E a S T u v S₂ d L P B
    hp hq hd hF hFD size hG hGI hIE haN lead high huv supp low norm other same
  exact .andI pair.andE₁ (jet_mul_congr _ _ _ _ _ (.eqRefl _)
    (jet_exponential_congr _ _ _ _ _ _ _ _ _ pair.andE₂.eqSymm))

#print axioms jet_exponential_congr
#print axioms tower_source_lift
#print axioms tower_source_lift_scalar

end LeanProofs.IPRA.Algebra.FiniteSeries
