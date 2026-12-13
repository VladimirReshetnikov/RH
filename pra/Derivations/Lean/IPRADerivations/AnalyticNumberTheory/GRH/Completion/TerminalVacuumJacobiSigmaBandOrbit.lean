import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandScale

/-! Read back a middle-third multiple in either orientation on the signed cyclic mesh. The complementary representative is reduced before the final test. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open TerminalVacuumJacobiSigmaDoubleClock (times)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (euclidean remainder quotient)
open TerminalVacuumJacobiSigmaBandScale (level reach middle)
open TerminalVacuumSignedPhaseMod (same_residue)
open private reduced_natural from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseAdd

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def band (N : PTm n) (a : ZT n) := middle N (remainder a N)

theorem below (N x : PTm n) (hN : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] middle N x) :
    Γ ⊢[PRAAx] lt x N := by
  refine .orE (lt_or_le x N) Prf.hyp0 ?_
  have bad : (le N x) :: Γ ⊢[PRAAx] le one zero := by
    have big : (le N x) :: Γ ⊢[PRAAx] le N x := Prf.hyp0
    ipra_le sl hN.wk+sl h.andE₂.wk+3*sl big
  exact .botE _ (succ_ne_zero (le_antisymm bad (zero_le _)))

theorem complement (N x : PTm n) (hN : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] middle N x) :
    Γ ⊢[PRAAx] middle N (monus N x) := by
  have eq := eq_add_of_le (le_of_lt (below N x hN h))
  exact .andI (by ipra_le sl h.andE₂ using rw [natEq eq]; ipra_simps; ring)
    (by ipra_le sl h.andE₁ using rw [natEq eq]; ipra_simps; ring)

theorem read (N x : PTm n) (a k : ZT n) (hN : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] middle N x)
    (e : Γ ⊢[PRAAx] ZT.eq (a-ZT.ofNat x) (ZT.ofNat N*k)) :
    Γ ⊢[PRAAx] band N a := by
  have r := (same_residue N a _ k hN e).eqTrans (reduced_natural N x hN (below N x hN h))
  have b := congrMul (.eqRefl (num 3)) r.eqSymm
  exact .andI (le_congr (.eqRefl _) b h.andE₁) (le_congr b (.eqRefl _) h.andE₂)

theorem low (N r : PTm n) (a : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hr : Γ ⊢[PRAAx] le one r) (hs : Γ ⊢[PRAAx] le (two*r) N)
    (e : Γ ⊢[PRAAx] remainder a N ≐ r) :
    Γ ⊢[PRAAx] band N (times (level N r) a) := by
  let T := level N r
  have h := (euclidean a N hN).andE₁
  refine read N (reach N r) _ (times T (quotient a N)) hN
    (TerminalVacuumJacobiSigmaBandScale.select N r hN hr hs) ?_
  ipra_lc [reach,times,T] 𝔞(unit (level N r))*(ZT.toZ_eq h+natEq e)

theorem high (N r : PTm n) (a : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hr : Γ ⊢[PRAAx] le one r) (hs : Γ ⊢[PRAAx] le (two*r) N)
    (e : Γ ⊢[PRAAx] N ≐ remainder a N+r) :
    Γ ⊢[PRAAx] band N (times (level N r) a) := by
  let T := level N r
  let x := reach N r
  have h := (euclidean a N hN).andE₁
  have hm := TerminalVacuumJacobiSigmaBandScale.select N r hN hr hs
  have eq := eq_add_of_le (le_of_lt (below N x hN hm))
  refine read N (monus N x) _ (times T (quotient a N+ZT.ofNat one)-ZT.ofNat one) hN
    (complement N x hN hm) ?_
  ipra_lc [x,reach,times,T] 𝔞(unit (level N r))*(ZT.toZ_eq h-natEq e)+natEq eq

#print axioms below
#print axioms complement
#print axioms read
#print axioms low
#print axioms high

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandOrbit
