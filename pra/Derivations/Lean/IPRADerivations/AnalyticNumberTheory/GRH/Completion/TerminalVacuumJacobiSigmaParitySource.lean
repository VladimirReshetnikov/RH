import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityRank

/-! Every signed pair retained by the skew mask has a computable cell in the finite parity rectangle. The branch and both positions are unique. -/

set_option autoImplicit false
set_option maxHeartbeats 135000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParitySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient subst_quotient)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open RationalIntegerNormalization (positivePart negativePart positivePart_congr negativePart_congr
  parts_value subst_positivePart subst_negativePart)
open TerminalVacuumJacobiIndex (mode stepIndex subst_mode)
open TerminalVacuumJacobiSigmaParityInverse (bit first second comesFrom readback cover)
open TerminalVacuumJacobiSigmaParityRadius (inBox width support)
open TerminalVacuumJacobiSigmaParityRank (count bound encode)
open TerminalVacuumJacobiSigmaParityIndex (column)
open TerminalVacuumJacobiSigmaParityDecode (decode side number)
local notation "indexOf" => TerminalVacuumJacobiSigmaParityRank.rank

variable {n : ℕ} {Γ : List (Fm PTm n)}

def site (odd : Bool) (L t u : PTm n) (i j : ZT n) :=
  comesFrom odd i j (⟨t,L⟩ : ZT n) (⟨u,L⟩ : ZT n)

private theorem change (odd : Bool) (i j x y w z : ZT n)
    (h : Γ ⊢[PRAAx] comesFrom odd i j x y)
    (e : Γ ⊢[PRAAx] ZT.eq x w) (p : Γ ⊢[PRAAx] ZT.eq y z) :
    Γ ⊢[PRAAx] comesFrom odd i j w z := by
  refine .andI (by ipra_lc ZT.toZ_eq h.andE₁+ZT.toZ_eq e+ZT.toZ_eq p) ?_
  have q := ZT.toZ_eq h.andE₂
  cases odd <;> simp only [column,Bool.false_eq_true,if_false,if_true] at q ⊢ <;>
    ipra_lc q+ZT.toZ_eq e-ZT.toZ_eq p

theorem position (L : PTm n) (i j : ZT n) (h : Γ ⊢[PRAAx] inBox L i j) :
    let t := indexOf L (first i j)
    let u := indexOf L (second i j)
    Γ ⊢[PRAAx] lt t (count L) ⋏ lt u (count L) ⋏
      (site false L t u i j ⋎ site true L t u i j) := by
  intro t u
  have x := encode L _ h.andE₁
  have y := encode L _ h.andE₂
  exact .andI x.andE₁ (.andI y.andE₁ (.orE (cover i j)
    (.orI₁ (change false i j _ _ _ _ Prf.hyp0 x.andE₂.wk y.andE₂.wk))
    (.orI₂ (change true i j _ _ _ _ Prf.hyp0 x.andE₂.wk y.andE₂.wk))))

theorem unique (odd : Bool) (L t u : PTm n) (i j : ZT n)
    (ht : Γ ⊢[PRAAx] lt t (count L)) (hu : Γ ⊢[PRAAx] lt u (count L))
    (h : Γ ⊢[PRAAx] site odd L t u i j) :
    Γ ⊢[PRAAx] TerminalVacuumJacobiSigmaParityInverse.branch i j ≐ bit odd ⋏
      indexOf L (first i j) ≐ t ⋏ indexOf L (second i j) ≐ u := by
  have z := readback odd i j _ _ h
  exact .andI z.andE₁ (.andI (TerminalVacuumJacobiSigmaParityRank.inverse _ _ _ ht z.andE₂.andE₁)
    (TerminalVacuumJacobiSigmaParityRank.inverse _ _ _ hu z.andE₂.andE₂))

theorem retained (odd : Bool) (L t u : PTm n) (i j : ZT n)
    (ht : Γ ⊢[PRAAx] lt t (count L)) (hu : Γ ⊢[PRAAx] lt u (count L))
    (h : Γ ⊢[PRAAx] site odd L t u i j) :
    Γ ⊢[PRAAx] inBox L i j := by
  have z := readback odd i j _ _ h
  exact .andI (le_congr (zabs_congr (ZT.toZ_eq z.andE₂.andE₁).symm) (.eqRefl _) (bound L t ht))
    (le_congr (zabs_congr (ZT.toZ_eq z.andE₂.andE₂).symm) (.eqRefl _) (bound L u hu))

#print axioms position
#print axioms unique
#print axioms retained

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParitySource
