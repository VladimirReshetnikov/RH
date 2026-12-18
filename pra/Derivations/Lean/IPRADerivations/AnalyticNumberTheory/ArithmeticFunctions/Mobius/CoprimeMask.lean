import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.MobiusBounds
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics

/-! Expand the coprimality mask on the divisor range of a fixed modulus. Splitting by Möbius signs
keeps every sum natural-valued. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiCoprimeMobius

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN)
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusBounds (GP GN G_at sum_congr_pair cancel_gen)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_dvd' gcd_greatest' dvd_trans' dvd_le')
open LeanProofs.IPRA.Signum (sg sg_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The two signs of Möbius at the same prime cutoff. -/
abbrev positiveMobius : PTm 2 := muP (var 1) (var 0)
abbrev negativeMobius : PTm 2 := muN (var 1) (var 0)

/-- The divisor coefficient depends only on the modulus and the divisor index. -/
def coefficient (f : PTm 2) (b e : PTm n) : PTm n :=
  sg e*eqb (rem b e) zero*inst2 f e (succ b)

/-- A coefficient is included also when its index divides the argument. -/
def divisorBody (f : PTm 2) : PTm 2 :=
  coefficient f (fstT (var 1)) (var 0)*eqb (rem (sndT (var 1)) (var 0)) zero

ipra_subst coefficient [subst_inst2]

/-- Expose the factor which is constant on an entire column of multiples. -/
theorem divisor_at (f : PTm 2) (b v e : PTm n) :
    Γ ⊢[PRAAx] inst2 (divisorBody f) e (pairT b v) ≐
      coefficient f b e*eqb (rem v e) zero := by
  ipra_eval [divisorBody]

private theorem common_divisibility (v b e : PTm n) (hv : Γ ⊢[PRAAx] le one v)
    (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) :
    Γ ⊢[PRAAx] eqb (rem (gcd v b) e) zero ≐ eqb (rem b e) zero*eqb (rem v e) zero := by
  let k := gcd v b
  have kPos := gcd_pos (B := b) (Common.pos_of_one_le hv)
  have parts := gcd_dvd' (b := b) (Common.pos_of_one_le hv)
  ipra_rcases (eq_or_ne (rem k e) zero) as both | missing with [he, kPos, parts]
  · have bv := eqb_of_eq (dvd_trans' he kPos both parts.andE₁)
    have bb := eqb_of_eq (dvd_trans' he kPos both parts.andE₂)
    ipra_rw! [eqb_of_eq both, bv, bb]
  · ipra_rcases (eq_or_ne (rem b e) zero) as bGood | bBad with [missing, he]
    · ipra_rcases (eq_or_ne (rem v e) zero) as vGood | vBad with [bGood, missing, he]
      · exact .botE _ (missing.impE (gcd_greatest' he vGood bGood))
      · ipra_rw! [eqb_of_ne missing, eqb_of_ne vBad]
    · ipra_rw! [eqb_of_ne missing, eqb_of_ne bBad]

private theorem common_mask (v b e : PTm n) (hv : Γ ⊢[PRAAx] le one v) :
    Γ ⊢[PRAAx] sg e*eqb (rem (gcd v b) e) zero ≐
      (sg e*eqb (rem b e) zero)*eqb (rem v e) zero := by
  ipra_rcases (zero_or_succ e) as zeroIndex | positiveIndex with [hv]
  · ipra_rw! [(Common.congrSg zeroIndex).eqTrans sg_zero]
  · ipra_rw! [common_divisibility v b e hv positiveIndex]

private theorem mobius_reads (b v e : PTm n) (hv : Γ ⊢[PRAAx] le one v) :
    let N := succ b
    let k := gcd v b
    Γ ⊢[PRAAx]
      (inst2 GP e (pairT N k) ≐ inst2 (divisorBody positiveMobius) e (pairT b v)) ⋏
      (inst2 GN e (pairT N k) ≐ inst2 (divisorBody negativeMobius) e (pairT b v)) := by
  intro N k
  have weights := G_at (Γ := Γ) e N k
  have mask := common_mask v b e hv
  ipra_split
  · ipra_rw [weights.andE₁, divisor_at positiveMobius b v e]
    unfold coefficient
    have pos : Γ ⊢[PRAAx] inst2 positiveMobius e N ≐ muP N e := by
      simpa [inst2, positiveMobius] using (Prf.eqRefl (Γ := Γ) (Ax := PRAAx) (muP N e))
    ipra_lc 𝔞 (muP N e)*natEq mask - 𝔞 (sg e)*𝔞 (eqb (rem b e) zero)*𝔞 (eqb (rem v e) zero)*natEq pos
  · ipra_rw [weights.andE₂, divisor_at negativeMobius b v e]
    unfold coefficient
    have neg : Γ ⊢[PRAAx] inst2 negativeMobius e N ≐ muN N e := by
      simpa [inst2, negativeMobius] using (Prf.eqRefl (Γ := Γ) (Ax := PRAAx) (muN N e))
    ipra_lc 𝔞 (muN N e)*natEq mask - 𝔞 (sg e)*𝔞 (eqb (rem b e) zero)*𝔞 (eqb (rem v e) zero)*natEq neg

/-- The original mask `[gcd(v,b)=1]` is the difference between the two
finite Möbius divisor sums over `e ≤ b`. -/
theorem mask_expansion (b v : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hv : Γ ⊢[PRAAx] le one v) :
    Γ ⊢[PRAAx] ap2 (sumF (divisorBody positiveMobius)) (succ b) (pairT b v) ≐
      ap2 (sumF (divisorBody negativeMobius)) (succ b) (pairT b v)+eqb (gcd v b) one := by
  let k := gcd v b
  let N := succ b
  have vPos := Common.pos_of_one_le hv
  have kPos := gcd_pos (B := b) vPos
  have cutoff := Order.succ_le_succ (dvd_le' kPos (gcd_dvd' (b := b) vPos).andE₂ (Common.pos_of_one_le hb))
  have expand := cancel_gen kPos cutoff cutoff
  have read := sum_congr_pair (Γ := Γ) GP GN (divisorBody positiveMobius) (divisorBody negativeMobius)
    N (pairT N k) (pairT b v) (by
      have packed : (fun i : Fin 2 => Syn.subst (fun j => var j.succ) (![v, b] i)) =
          ![Syn.shift v, Syn.shift b] := by
        funext i
        fin_cases i <;> rfl
      ipra_enter [within] with [hv] using [N, k]
      rw [packed]
      exact mobius_reads (Syn.shift b) (Syn.shift v) (var 0) hv)
  ipra_rw [← read.andE₁, expand, read.andE₂]

#print axioms mask_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiCoprimeMobius

namespace LeanProofs.IPRA.AnalyticNumberTheory.CoprimeMask

export GRH.JacobiCoprimeMobius (positiveMobius negativeMobius coefficient divisorBody
  subst_coefficient divisor_at mask_expansion)

end LeanProofs.IPRA.AnalyticNumberTheory.CoprimeMask
