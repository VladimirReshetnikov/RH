import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistOddPartPairDecoder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistOddPartSquareTest
import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.InductTactics

/-! An accepted square pair has an address in the ordinary rectangular
box `{1,2} × [1,2N]^3`. Reading the address recovers both original
indices and the exact integer argument of the reciprocal weight. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquarePairBox

open_ipra
open TwistOddPartPairDecoder (pairScale bounded_pair_decoder)
open TwistOddPartSquare (oddPart liftRoot)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open TwistOddPartSquareTest (pairRoot squarePairBit accepted_pair)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private def divisor (a b : PTm n) : PTm n :=
  gcd (pairScale a b*a) (liftRoot (a*b) (pairRoot a b))

private def leftFactor (a b : PTm n) : PTm n :=
  quo (pairScale a b*a) (divisor a b)

private def rightFactor (a b : PTm n) : PTm n :=
  quo (liftRoot (a*b) (pairRoot a b)) (divisor a b)

private def commonFactor (a b : PTm n) : PTm n :=
  quo (divisor a b) (leftFactor a b)

private def appendDigit (B j a : PTm n) : PTm n := j*B+pred a

/-- Number of addresses in the two boxes for the two possible scales. -/
def boxSize (N : PTm n) : PTm n := ((two*(two*N))*(two*N))*(two*N)

/-- Read the positive scale and factors from a rectangular address. -/
def scaleAt (B j : PTm n) : PTm n := succ (quo (quo (quo j B) B) B)
def commonAt (B j : PTm n) : PTm n := succ (rem (quo (quo j B) B) B)
def leftAt (B j : PTm n) : PTm n := succ (rem (quo j B) B)
def rightAt (B j : PTm n) : PTm n := succ (rem j B)

def leftRead (B j : PTm n) : PTm n :=
  quo (commonAt B j*(leftAt B j*leftAt B j)) (scaleAt B j)

def rightRead (B j : PTm n) : PTm n :=
  commonAt B j*(rightAt B j*rightAt B j)

/-- The address of the canonical factors supplied by the square-pair decoder. -/
def boxAddress (N a b : PTm n) : PTm n :=
  let B := two*N
  appendDigit B (appendDigit B (appendDigit B (pred (pairScale a b)) (commonFactor a b))
    (leftFactor a b)) (rightFactor a b)

ipra_subst oddPart [val, pw, quo, subst_ap2, two]
ipra_subst liftRoot [val, pw, half, par, subst_ap1, subst_ap2, two]
ipra_subst pairRoot [isqrt, subst_ap1]
ipra_subst pairScale [val, pw, par, subst_ap1, subst_ap2, two]
ipra_subst squarePairBit [subst_eqb]
@[simp] private theorem subst_divisor {m : ℕ} (σ : Fin n → PTm m) (a b : PTm n) :
    Syn.subst σ (divisor a b) = divisor (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [divisor, gcd, subst_ex2, ConciseIPRA.PTm.subst_succ, PTm.subst_mul,
    subst_liftRoot, subst_pairRoot, subst_pairScale]
ipra_subst leftFactor
ipra_subst rightFactor
ipra_subst commonFactor
ipra_subst appendDigit
ipra_subst boxSize
ipra_subst scaleAt
ipra_subst commonAt
ipra_subst leftAt
ipra_subst rightAt
ipra_subst leftRead
ipra_subst rightRead
ipra_subst boxAddress

private theorem append_read (B j a : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a) (cap : Γ ⊢[PRAAx] le a B) :
    Γ ⊢[PRAAx] (quo (appendDigit B j a) B ≐ j) ⋏ (succ (rem (appendDigit B j a) B) ≐ a) := by
  have hf := Common.pos_of_one_le ha
  have read := BlockSum.qr_block (i := j) (Common.pos_of_one_le hB) (le_congr hf (.eqRefl B) cap)
  exact .andI read.andE₁ ((congrSucc read.andE₂).eqTrans hf.eqSymm)

private theorem append_bound (B j J a : PTm n)
    (hi : Γ ⊢[PRAAx] lt j J) (ha : Γ ⊢[PRAAx] le one a) (cap : Γ ⊢[PRAAx] le a B) :
    Γ ⊢[PRAAx] lt (appendDigit B j a) (J*B) := by
  have h := Common.pos_of_one_le ha
  unfold appendDigit
  ipra_le 𝔞 B*sl hi + sl cap with natEq h

private theorem box_read (B s g u v : PTm n)
    (hs : Γ ⊢[PRAAx] le one s)
    (hg : Γ ⊢[PRAAx] le one g) (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v)
    (cg : Γ ⊢[PRAAx] le g B) (cu : Γ ⊢[PRAAx] le u B) (cv : Γ ⊢[PRAAx] le v B) :
    let j := appendDigit B (appendDigit B (appendDigit B (pred s) g) u) v
    Γ ⊢[PRAAx] (scaleAt B j ≐ s) ⋏ (commonAt B j ≐ g) ⋏ (leftAt B j ≐ u) ⋏ (rightAt B j ≐ v) := by
  intro j
  have hB := le_trans hg cg
  let row := appendDigit B (pred s) g
  let cell := appendDigit B row u
  have gr := append_read B (pred s) g hB hg cg
  have ur := append_read B row u hB hu cu
  have vr := append_read B cell v hB hv cv
  have quo₂ := (congrAp2 quoF vr.andE₁ (.eqRefl B)).eqTrans ur.andE₁
  have scale := (congrSucc ((congrAp2 quoF quo₂ (.eqRefl B)).eqTrans gr.andE₁)).eqTrans
    (Common.pos_of_one_le hs).eqSymm
  have common := (congrSucc (congrAp2 remF quo₂ (.eqRefl B))).eqTrans gr.andE₂
  have left := (congrSucc (congrAp2 remF vr.andE₁ (.eqRefl B))).eqTrans ur.andE₂
  exact .andI scale (.andI common (.andI left vr.andE₂))

/-- The square branch injects into the box and its coordinate product
squares to the scaled argument of the original weight. -/
theorem accepted_box_address (N a b : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (haN : Γ ⊢[PRAAx] le a N) (hbN : Γ ⊢[PRAAx] le b N)
    (accept : Γ ⊢[PRAAx] squarePairBit a b ≐ one) :
    let B := two*N
    let j := boxAddress N a b
    let w := commonAt B j*leftAt B j*rightAt B j
    Γ ⊢[PRAAx] lt j (boxSize N) ⋏ (leftRead B j ≐ a) ⋏ (rightRead B j ≐ b) ⋏
      (scaleAt B j*(a*b) ≐ w*w) := by
  intro B j w
  let s := pairScale a b
  let g := commonFactor a b
  let u := leftFactor a b
  let v := rightFactor a b
  have facts := bounded_pair_decoder a b (pairRoot a b) N ha hb haN hbN (accepted_pair a b accept)
  change Γ ⊢[PRAAx] (s ≐ one ⋎ s ≐ two) ⋏ (a ≐ quo (g*(u*u)) s) ⋏ (b ≐ g*(v*v)) ⋏
    (s*a ≐ g*(u*u)) ⋏ le one g ⋏ le one u ⋏ le one v ⋏ le g B ⋏ le u B ⋏ le v B at facts
  ipra_obtain ⟨sc, ar, br, sa, pg, pu, pv, cg, cu, cv⟩ := facts
  have sBounds : Γ ⊢[PRAAx] le one s ⋏ le s two := by
    ipra_cases sc as [es, es]
    · exact .andI (le_congr (.eqRefl _) es.eqSymm (le_refl one))
        (le_congr es.eqSymm (.eqRefl _) Common.one_le_two)
    · exact .andI (le_congr (.eqRefl _) es.eqSymm Common.one_le_two)
        (le_congr es.eqSymm (.eqRefl _) (le_refl two))
  have leading := le_congr (Common.pos_of_one_le sBounds.andE₁) (.eqRefl _) sBounds.andE₂
  have tight := append_bound B _ _ v (append_bound B _ _ u (append_bound B _ _ g leading pg cg) pu cu) pv cv
  ipra_obtain ⟨sr, gr, ur, vr⟩ := box_read B s g u v sBounds.andE₁ pg pu pv cg cu cv
  have aBack := (congrAp2 quoF (congrMul gr (congrMul ur ur)) sr).eqTrans ar.eqSymm
  have bBack := (congrMul gr (congrMul vr vr)).eqTrans br.eqSymm
  have exactProduct : Γ ⊢[PRAAx] s*(a*b) ≐ (g*u*v)*(g*u*v) := by
    ipra_lc 𝔞 b*natEq sa + 𝔞 g*𝔞 u*𝔞 u*natEq br
  have productRead := congrMul (congrMul gr ur) vr
  exact .andI tight (.andI aBack (.andI bBack
    ((congrMul sr (.eqRefl _)).eqTrans (exactProduct.eqTrans (congrMul productRead productRead).eqSymm))))

#print axioms accepted_box_address

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquarePairBox
