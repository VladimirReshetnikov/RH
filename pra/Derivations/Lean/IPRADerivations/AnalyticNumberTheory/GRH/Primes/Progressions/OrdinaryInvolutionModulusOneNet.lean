import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionFixedNet
import IPRADerivations.Core.RewriteTactics

/-! Use the original progression to supply the candidate primes and test
only their tables at modulus one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionModulusOneNet

open_ipra
open TwistAuditCertificate (passNet pass_net_margin_mono)
open TwistChoiceCount (gammaExponent)
open TwistChoiceSelection (parameters candidateBit chosen)
open TwistThetaEulerSchedule (shellCount finalWidth finalCutoff choose_of_euler_supply)
open TwistThetaExcludedMask (acceptsUpTo)
open TwistThetaFixedMargin (marginAtWidth subst_marginAtWidth margin_positive shell_margin_le)
open TwistThetaFixedNetChoice (localNetUpTo subst_localNetUpTo netData netTest net_test_at)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaWidthAnnulus (primeCutoff widthAt subst_primeCutoff subst_widthAt)
open TwistThetaWidthChoice (acceptsOnWidths)
open OrdinaryInvolutionFixedNet (eulerCutoff euler_supply)
open OrdinaryInvolutionLogEulerRows (modulus residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the same chart, stage and net from the selector data while
evaluating the table at modulus one. -/
def test : PTm 2 := inst2 netTest (var 0) (pairT one (sndT (var 1)))

theorem test_at (d J ks points B : PTm n) :
    Γ ⊢[PRAAx] Fm.iff
      (inst2 test d (parameters modulus residue (netData J ks points B)) ≐ zero)
      (passNet one d J ks points B) := by
  let data := netData J ks points B
  have read : Γ ⊢[PRAAx] sndT (parameters modulus residue data) ≐ pairT residue data := by
    unfold parameters
    exact snd_pair _ _
  have input : Γ ⊢[PRAAx]
      inst2 test d (parameters modulus residue data) ≐ inst2 netTest d (parameters one residue data) := by
    have composed :
        inst2 test d (parameters modulus residue data) =
          inst2 netTest d (pairT one (sndT (parameters modulus residue data))) := by
      unfold test inst2
      rw [Syn.subst_subst]
      congr 1
      funext i
      fin_cases i <;> simp [one]
    rw [composed]
    change Γ ⊢[PRAAx] inst2 netTest d (pairT one (sndT (parameters modulus residue data))) ≐
      inst2 netTest d (pairT one (pairT residue data))
    ipra_congr! with [read] using [subst_inst2]
  refine .iffI ?_ ?_
  · ipra_enter [ok] with [input]
    exact (net_test_at d one residue J ks points B).iffMp (input.eqSymm.eqTrans ok)
  · ipra_enter [ok] with [input]
    exact input.eqTrans ((net_test_at d one residue J ks points B).iffMpr ok)

/-- A modulus-one net is tested at every unmarked prime in the actual
progression and at each original detector width. -/
def localNets (k W H h J ks points s p z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift H) ⟶
    let V := widthAt (Syn.shift W) (succ (var 0))
    let y := parameters modulus residue (selectorData modulus (Syn.shift k) V (Syn.shift s) (Syn.shift p) (Syn.shift z))
    localNetUpTo one (primeCutoff modulus (Syn.shift k) V) y
      (Syn.shift J) (Syn.shift ks) (Syn.shift points) (marginAtWidth modulus V (Syn.shift h)))

/-- The margin proved at modulus one pays the progression selector's
margin at the same scaled width. -/
theorem modulus_one_margin_le (W h : PTm n) :
    Γ ⊢[PRAAx] le (marginAtWidth one (modulus*W) h) (marginAtWidth modulus W h) := by
  let X := modulus*W
  let B := X*X+num 3
  have exponents : Γ ⊢[PRAAx] le (two*one+gammaExponent h+one) (two*modulus+gammaExponent h+one) := by
    ipra_le! using [modulus]
  have powers := pw_le_pw_exp Common.one_le_two exponents
  have square : Γ ⊢[PRAAx] B ≐ (one*X)*(one*X)+num 3 := by unfold B; ipra_ring
  have scaled := mul_le_mul_left (num 4) (mul_le_mul_right B powers)
  unfold marginAtWidth
  exact le_congr (congrMul (.eqRefl _) (congrMul (.eqRefl _) square)) (.eqRefl _) scaled

private theorem accept_up_to (D y J ks points B C : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hBC : Γ ⊢[PRAAx] le B C)
    (rows : Γ ⊢[PRAAx] localNetUpTo one D y J ks points B) :
    Γ ⊢[PRAAx] acceptsUpTo test selector D (parameters modulus residue (netData J ks points C)) y := by
  unfold acceptsUpTo
  ipra_enter [inRange, candidate, unmarked] with [rows, hB, hBC] using [subst_localNetUpTo, modulus, residue]
  ipra_scope d sh _
  ipra_specialize rows at d as point with [inRange, candidate, unmarked]
    using [localNetUpTo, TwistAuditCertificate.subst_passNet, Syn.subst_shift, Syn.shift_subst, Syn.subst_subst]
  exact (test_at d (sh J) (sh ks) (sh points) (sh C)).iffMpr
    (pass_net_margin_mono one d (sh J) (sh ks) (sh points) (sh B) (sh C) hB hBC point)

private theorem accepts (k W H h J ks points s p z : PTm n)
    (localPass : Γ ⊢[PRAAx] localNets k W H h J ks points s p z) :
    let C := marginAtWidth modulus (widthAt W H) h
    Γ ⊢[PRAAx] acceptsOnWidths test modulus residue k W H (netData J ks points C) s p z := by
  intro C
  unfold acceptsOnWidths
  unfold localNets at localPass
  ipra_enter [hi] using [C, subst_marginAtWidth, subst_widthAt, modulus, residue]
  ipra_scope i sh Δ shifting [W, H, h, J, ks, points, k, s, p, z]
  let V := widthAt W' (succ i)
  let D := primeCutoff modulus k' V
  let y := parameters modulus residue (selectorData modulus k' V s' p' z')
  let B := marginAtWidth modulus V h'
  have rows : Δ ⊢[PRAAx] localNetUpTo one D y J' ks' points' B := localPass.allOpen.wk.impE hi
  have hB := margin_positive (Γ := Δ) modulus V h'
  have hBC := shell_margin_le modulus W' h' i H' hi
  exact accept_up_to D y J' ks' points' B (marginAtWidth modulus (widthAt W' H') h') hB hBC rows

/-- The exact Euler supply now selects a prime in the original
progression whose literal modulus-one tables pass everywhere on the net. -/
theorem choose_modulus_one_net (k W h J ks points s p z pᵣ : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hk : Γ ⊢[PRAAx] le two k)
    (localPass : Γ ⊢[PRAAx] localNets k W (shellCount (eulerCutoff k W)) h J ks points s p z) :
    let Z := eulerCutoff k W
    let C := marginAtWidth modulus (finalWidth W Z) h
    let D := finalCutoff modulus k W Z
    let X := parameters modulus residue (netData J ks points C)
    let d := chosen test D X
    Γ ⊢[PRAAx] le d D ⋏ (candidateBit d X ≐ one) ⋏ passNet one d J ks points C := by
  intro Z C D X d
  have hq : Γ ⊢[PRAAx] le one (modulus : PTm n) := by unfold modulus; ipra_le!
  have selected := choose_of_euler_supply test modulus residue k W Z (netData J ks points C) s p z pᵣ
    hq hW hk (euler_supply k W) (accepts k W (shellCount Z) h J ks points s p z localPass)
  ipra_rcases selected as ⟨inRange, candidate, passes⟩
  exact .andI inRange (.andI candidate ((test_at d J ks points C).iffMp passes))

#print axioms test_at
#print axioms modulus_one_margin_le
#print axioms choose_modulus_one_net

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionModulusOneNet
