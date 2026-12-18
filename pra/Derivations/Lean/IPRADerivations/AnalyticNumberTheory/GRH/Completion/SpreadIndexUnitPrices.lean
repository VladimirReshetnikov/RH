import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalDiagonalComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitScale

/-! # Reader-only bounds for the two primary packets

With identity filling and binary coefficients, neither packet incurs
any positive local cost beyond the supplied reader price. Compare the
actual scalar volume with the product charging this price on both sides
up to the same finite horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Primes (prime)
open RationalAddressMap (decoderList subst_decoderList)
open RationalAddressScale (binaryList exponent_binary)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalMatrixValuation (globalScale_identity globalScale_lower)
open RationalPolynomialDiagonal (pairedAmount amount_compare)
open RationalPrimeValuation (value subst_value absCross)
open RationalPrimeValuationOrder (value_one zle_congr)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalLatticeSample (packetScales groupMap responseMap unitList subst_unitList binary_unitDecoder)
open TerminalTraceGram (Data)

namespace TerminalIndexStack.BasisExponents

variable {n : ℕ} {Γ : List (Fm PTm n)} {p L m : PTm n}

theorem binary_packet (P c N k G X r : PTm n) (b : ZT n) {f : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] binaryList L m)
    (hf : Γ ⊢[PRAAx] zle f (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle ((packetScales p L m P c N k G X r).projected f b) b := by
  have u := exponent_binary responseMap (pairT P G) (c*G) X N hp h
  have v := exponent_binary groupMap P c G one hp h
  dsimp only [packetScales,PacketExponents.projected]
  ipra_zle zsl hf + zsl u + zsl v

variable (a : Data 1) (A r : PTm 1)

theorem binary_costs (x : PTm n) (j : ZT n) (d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] binaryList (scalarAt A x) (scalarAt a.degree x))
    (id : a.filling = identityMat a.coordinates) (sq : a.rows = a.coordinates) :
    Γ ⊢[PRAAx] zle (leftCost a A r p x j) j ⋏
      zle (rightCost a A r p x j d) (j + ZT.ofNat d) := by
  have hf : Γ ⊢[PRAAx] zle (value p (filling a p x)) (ZT.ofNat zero) := by
    have e := (globalScale_lower (scalarAt a.filling x) (scalarAt a.rows x)
      (scalarAt a.coordinates x) hp).andE₂
    refine zle_congr (ZT.derive rfl) ?_ e
    simp only [id,sq,scalarAt,subst_identityMat]
    ipra_rw [globalScale_identity _] using [ZT.eq,subst_value]
    exact (value_one p hp).andE₂
  exact .andI (binary_packet _ _ _ _ _ _ _ _ hp h hf) (binary_packet _ _ _ _ _ _ _ _ hp h hf)

theorem unit_costs (x : PTm n) (j : ZT n) (d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (deg : a.degree = one) (id : a.filling = identityMat a.coordinates)
    (sq : a.rows = a.coordinates) :
    Γ ⊢[PRAAx] zle (leftCost a (decoderList unitList) r p x j) j ⋏
      zle (rightCost a (decoderList unitList) r p x j d) (j + ZT.ofNat d) := by
  refine binary_costs a _ r x j d hp ?_ id sq
  simp only [deg,scalarAt,subst_decoderList,subst_unitList,PTm.subst_succ,PTm.subst_zero]
  exact binary_unitDecoder

def readerAmount (z j : ZT 2) (N r : PTm 1) := pairedAmount (j-z) (j-z) (var 0) N r

private theorem read (e : ZT 2) : e.subst ![var 0,Syn.shift (var 0 : PTm 1)] = e := by
  change (⟨inst2 e.pos (var 0) (var 1),inst2 e.neg (var 0) (var 1)⟩ : ZT 2) = e
  rw [inst2_vars,inst2_vars]

theorem unit_amount {Δ : List (Fm PTm 1)} (z j : ZT 2) (N : PTm 1)
    (deg : a.degree = one) (id : a.filling = identityMat a.coordinates)
    (sq : a.rows = a.coordinates) :
    let u := uniformAmount a (decoderList unitList) r z j N
    let v := readerAmount z j N r
    Δ ⊢[PRAAx] le (absCross u v) (absCross v u) := by
  intro u v
  let B : PTm 1 := decoderList unitList
  refine amount_compare (leftDeficit a B r z j) (rightDeficit a B r z j)
    (j-z) (j-z) (var 0) N r ?_
  rw [read, read, read]
  ipra_enter [hp,_h]
  have h := unit_costs a r (var 1) j zero hp deg id sq
  unfold leftDeficit rightDeficit B
  ipra_zle zsl h.andE₁ + zsl h.andE₂

#print axioms unit_costs
#print axioms unit_amount

end TerminalIndexStack.BasisExponents

namespace SpreadRamifiedIndex.RegularWitness

open TerminalIndexStack.BasisExponents (readerAmount unit_amount)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

theorem unit_volume :
    let a := w.padded S t D
    let z := a.withLinearField.mirrorSeed S t D (a.linearMap S t D)
    let o := z.orbit
    let J := z.projection.span.reader
    let u := z.uniformVolumeAmount S t D
    let v := readerAmount (o.basisAllowance S t D) (o.readerPrice J) (o.horizon S t D J)
      (o.selectedRank S t D)
    Γ ⊢[PRAAx] le (absCross u v) (absCross v u) := by
  intro a z o J u v
  exact unit_amount o.profile (o.selectedRank S t D) (o.basisAllowance S t D) (o.readerPrice J)
    (o.horizon S t D J) rfl rfl rfl

#print axioms unit_volume

end SpreadRamifiedIndex.RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
