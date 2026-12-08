import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ShortSideCapBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ShortSideCapNative

/-!
# The covolume cap of the join from the projected packet

`ShortSideCapNative.projected_volume_order` bounds the named determinant `projectedVolume a` of the
projected packet, at the datum `projectedPoint …`, by `exp(total/Dc)` for every `total` with
`k·fin ≤ total`. At `k := r` and `total :=` the short exponent of the join, its conclusion is the
formula `TerminalJoinNamedCovolume.covolumeCap` at

    vol := projectedVolume a,   point := projectedPoint F c b N r q S R A B z,

and its hypothesis `budget` is `ShortSideCapBudget.shortBudget` at the per-column numerator `fin`.

* `cap_of_projected_caps`: `covolumeCap` from the hypotheses of the native-scale theorem;
* `near_bound_of_projected_caps`: the cofinal near bound of
  `TerminalJoinNamedCovolume.near_bound_of_named_covolume` with its hypothesis `cap` replaced by them.

The remaining hypotheses of `near_bound_of_projected_caps`, by owner (work packages of
`grh_ipra_proof_plan/generated/work_packages.tex`):

* public guards `srcF`, `srcG`, `large`, `hM`, and the sizes `hr`, `hrv`, `hDc`;
* B2: `rank` (`rankFraction`); C4: `reserve` (`roundingReserve`);
* A1, the caps on the lifted columns: `finite` (`chainCaps`), `bound` (`packetBounds`), `error`
  (`packetDistances`), `hf` (bounded filling entries), `hg`, `gr` (the chain exponent name is a regular
  real name with bounded samples), `den`, `chain` (`chainReadback`), and the sizes `hb`, `hc`, `hq`;
* A2, the local index and colength terms: `divides`, `read`, `firstPresent`, `secondPresent`,
  `firstMatrices`, `secondMatrices`, `scale` (`groupScale`), `count` (`classCount`), `hX`, `hp₀`, `hp₁`,
  `target` (`finalReadback`), `lossBound` (`nativeLoss`) and `budget` (`shortBudget`);
* C2 with C3: `floor` (`covolumeFloor`), stated for the same name `projectedVolume a` and the same
  datum `projectedPoint …` as the cap. That the lower bound of the long side concerns this determinant
  observer is the common-object identification.

None of them is proved here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ShortSideCapProjected

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRadiusExponentialName (input)
open GaussianSignedNameExponentialOrder (realSamples)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderHarmonicBound (remainderDen remainderNeg remainderPos)
open PrimeRemainderPairedNearBound (nearSource)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalNamedCovolumeComparison (shortExponent)
open TerminalRowGramVariation (entriesBounded)
open TerminalJoinNearBound (left right loss rankFraction roundingReserve)
open TerminalJoinNamedCovolume (covolumeCap covolumeFloor near_bound_of_named_covolume)
open ShortSideCapBudget (shortBudget)
open ShortSideCapNative

variable {Γ : List (Fm PTm 1)}

/-- **The covolume cap of the join** for the named determinant of the projected packet, from the
hypotheses of the native-scale theorem and the short budget at the per-column numerator `fin`. -/
theorem cap_of_projected_caps (s : Inputs) (a g : PR 2)
    (n t M r height gp gm eu Dc : PTm 1)
    (F c b N q S R A B z radius y Ec X G allowance p₀ p₁ rk tw fl C₀ C₁ : PTm 1)
    (fin : ZT 1) (main remainder gain err bNum lossNum : ZT 2) (Dp : PTm 2)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hq : Γ ⊢[PRAAx] le one q)
    (hX : Γ ⊢[PRAAx] le two X) (hDc : Γ ⊢[PRAAx] le one Dc)
    (hp₀ : Γ ⊢[PRAAx] le one p₀) (hp₁ : Γ ⊢[PRAAx] le one p₁)
    (divides : Γ ⊢[PRAAx] dvd q G)
    (read : Γ ⊢[PRAAx] G ≐ pw C₀ fl*pw C₁ fl)
    (firstPresent : Γ ⊢[PRAAx] le one C₀) (secondPresent : Γ ⊢[PRAAx] le one C₁)
    (firstMatrices : Γ ⊢[PRAAx] le C₀ (pw p₀ ((rk*tw)*(rk*tw))))
    (secondMatrices : Γ ⊢[PRAAx] le C₁ (pw p₁ ((rk*tw)*(rk*tw))))
    (scale : Γ ⊢[PRAAx] groupScale X p₀ p₁ rk tw fl)
    (count : Γ ⊢[PRAAx] classCount X c)
    (hf : Γ ⊢[PRAAx] entriesBounded F b N S)
    (hg : Γ ⊢[PRAAx] input g radius y) (gr : Γ ⊢[PRAAx] realSamples g y)
    (den : Γ.map Fm.shift ⊢[PRAAx] le one Dp)
    (chain : Γ.map Fm.shift ⊢[PRAAx] chainReadback g y main remainder gain err Dp)
    (target : Γ.map Fm.shift ⊢[PRAAx] finalReadback fin Dc main remainder gain err bNum lossNum Dp)
    (lossBound : Γ.map Fm.shift ⊢[PRAAx] nativeLoss X allowance err bNum lossNum Dp)
    (bound : Γ.map Fm.shift ⊢[PRAAx] packetBounds a c N r q R z)
    (error : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] packetDistances a c N r q A B z)
    (finite : Γ ⊢[PRAAx] chainCaps a g F c b N r q S R A B z radius y Ec)
    (budget : Γ ⊢[PRAAx] shortBudget s n t M r height gp gm eu fin) :
    Γ ⊢[PRAAx] covolumeCap s (projectedVolume a) n t M r height gp gm eu
      (projectedPoint F c b N r q S R A B z) Dc :=
  projected_volume_order a g F c b N r q S R A B z radius y Ec X G allowance Dc p₀ p₁ rk tw fl C₀ C₁
    fin (shortExponent r height (loss s n t M) (left s n t M) (right s n t M) gp gm eu)
    main remainder gain err bNum lossNum Dp hb hc hq hX hDc hp₀ hp₁ divides read firstPresent
    secondPresent firstMatrices secondMatrices scale count hf hg gr den chain target lossBound bound
    error finite budget

/-- **The cofinal near bound from the projected packet.** `near_bound_of_named_covolume` with its
hypothesis `cap` replaced by the hypotheses of the native-scale projected covolume theorem, the inputs
of the group-order bound, and the short budget. The hypothesis `floor` is stated for the determinant
observer of the projected packet: this is the common object of the two sides (C3). -/
theorem near_bound_of_projected_caps (s : Inputs) (a g : PR 2)
    (n t M r dim height gp gm eu el Dc : PTm 1)
    (F c b N q S R A B z radius y Ec X G allowance p₀ p₁ rk tw fl C₀ C₁ : PTm 1)
    (fin : ZT 1) (main remainder gain err bNum lossNum : ZT 2) (Dp : PTm 2)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (hDc : Γ ⊢[PRAAx] le one Dc)
    (rank : Γ ⊢[PRAAx] rankFraction s n t r dim)
    (reserve : Γ ⊢[PRAAx] roundingReserve s n t M r eu el)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hq : Γ ⊢[PRAAx] le one q)
    (hX : Γ ⊢[PRAAx] le two X)
    (hp₀ : Γ ⊢[PRAAx] le one p₀) (hp₁ : Γ ⊢[PRAAx] le one p₁)
    (divides : Γ ⊢[PRAAx] dvd q G)
    (read : Γ ⊢[PRAAx] G ≐ pw C₀ fl*pw C₁ fl)
    (firstPresent : Γ ⊢[PRAAx] le one C₀) (secondPresent : Γ ⊢[PRAAx] le one C₁)
    (firstMatrices : Γ ⊢[PRAAx] le C₀ (pw p₀ ((rk*tw)*(rk*tw))))
    (secondMatrices : Γ ⊢[PRAAx] le C₁ (pw p₁ ((rk*tw)*(rk*tw))))
    (scale : Γ ⊢[PRAAx] groupScale X p₀ p₁ rk tw fl)
    (count : Γ ⊢[PRAAx] classCount X c)
    (hf : Γ ⊢[PRAAx] entriesBounded F b N S)
    (hg : Γ ⊢[PRAAx] input g radius y) (gr : Γ ⊢[PRAAx] realSamples g y)
    (den : Γ.map Fm.shift ⊢[PRAAx] le one Dp)
    (chain : Γ.map Fm.shift ⊢[PRAAx] chainReadback g y main remainder gain err Dp)
    (target : Γ.map Fm.shift ⊢[PRAAx] finalReadback fin Dc main remainder gain err bNum lossNum Dp)
    (lossBound : Γ.map Fm.shift ⊢[PRAAx] nativeLoss X allowance err bNum lossNum Dp)
    (bound : Γ.map Fm.shift ⊢[PRAAx] packetBounds a c N r q R z)
    (error : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] packetDistances a c N r q A B z)
    (finite : Γ ⊢[PRAAx] chainCaps a g F c b N r q S R A B z radius y Ec)
    (budget : Γ ⊢[PRAAx] shortBudget s n t M r height gp gm eu fin)
    (floor : Γ ⊢[PRAAx] covolumeFloor s (projectedVolume a) n t M r dim height gp gm el
      (projectedPoint F c b N r q S R A B z) Dc) :
    let x : PTm 1 := var 0
    let config := atNear s n t
    let f := originalSource config s.leftModulus
    let near := nearSource config n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x))
      (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro x config f near D E
  exact near_bound_of_named_covolume s (projectedVolume a) n t M r dim height gp gm eu el
    (projectedPoint F c b N r q S R A B z) Dc srcF srcG large hM hr hrv hDc rank reserve floor
    (cap_of_projected_caps s a g n t M r height gp gm eu Dc F c b N q S R A B z radius y Ec X G
      allowance p₀ p₁ rk tw fl C₀ C₁ fin main remainder gain err bNum lossNum Dp hb hc hq hX hDc hp₀
      hp₁ divides read firstPresent secondPresent firstMatrices secondMatrices scale count hf hg gr
      den chain target lossBound bound error finite budget)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ShortSideCapProjected
