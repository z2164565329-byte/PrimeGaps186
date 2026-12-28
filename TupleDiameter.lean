import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The diameter obstruction for DHL[40, 2]

The forty admissible shifts in Equation (1.3) have the smallest possible
diameter. For the value H(40) = 186 see Clark and Jarvis, *Dense admissible
sequences*, Math. Comp. 70 (2001), 1713–1718.

We also characterize exactly which prime tests force this diameter.
The eight primes through 19 suffice. Each is indispensable even if every
other prime is tested. The proof is independent of the three project axioms.

Translate the least shift to zero. A shorter tuple would fit in [0, 185].
For each small prime, one of its nonzero classes is missing. Try every such
class and stop a branch as soon as fewer than forty positions remain.
The kernel checks the resulting finite calculation.
-/

open Finset

namespace PrimeGap186

/-- Test whether any sequence of exclusions survives, pruning small lists. -/
private noncomputable def fits : List ℕ → List ℕ → Bool
  | [], _ => true
  | p :: ps, xs => (List.range (p - 1)).any fun i =>
    let ys := xs.filter fun x => x % p != i + 1
    40 ≤ ys.length && fits ps ys

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private theorem no_fit : fits smallPrimes (List.range 186) = false := by
  decide +kernel

private theorem fits_of_subset {s : Finset ℕ} (hc : 40 ≤ #s)
    {ps xs : List ℕ} (hs : ∀ x ∈ s, x ∈ xs)
    (hm : ∀ p ∈ ps, ∃ r : ℕ, 0 < r ∧ r < p ∧ ∀ x ∈ s, x % p ≠ r) :
    fits ps xs = true := by
  induction ps generalizing xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨r, hr, hrp, h⟩ := hm p (by simp)
    have hsub : ∀ x ∈ s, x ∈ xs.filter (fun x => x % p != r) :=
      fun x hx => List.mem_filter.mpr ⟨hs x hx, bne_iff_ne.mpr (h x hx)⟩
    rw [fits, List.any_eq_true]
    refine ⟨r - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hr, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hc.trans ((card_le_card ?_).trans (List.toFinset_card_le _)), ?_⟩
    · exact fun x hx => List.mem_toFinset.mpr (hsub x hx)
    · exact ih hsub fun q hq => hm q (List.mem_cons_of_mem _ hq)

/-- A set of at least 40 integer shifts omitting a residue modulo each prime through
19 must have diameter at least 186. No assumptions on larger primes are needed. -/
theorem diameter_ge_186_of_small_primes (H : Finset ℤ) (hcard : 40 ≤ #H)
    (hadm : ∀ p : ℕ, p.Prime → p ≤ 19 → ∃ a : ZMod p, ∀ h ∈ H, (h : ZMod p) ≠ a) :
    ∃ x ∈ H, ∃ y ∈ H, 186 ≤ y - x := by
  have hne : H.Nonempty := card_pos.mp (by omega)
  let m := H.min' hne
  have hm : m ∈ H := min'_mem _ _
  have hmin : ∀ x ∈ H, m ≤ x := fun x hx => min'_le _ _ hx
  refine ⟨m, hm, ?_⟩
  by_contra! hn
  let s := H.image fun h => (h - m).toNat
  have hc : 40 ≤ #s := by
    unfold s
    rw [card_image_of_injOn]
    · exact hcard
    intro x hx y hy he
    change (x - m).toNat = (y - m).toNat at he
    have hmx := hmin x hx
    have hmy := hmin y hy
    omega
  have hs : ∀ x ∈ s, x ∈ List.range 186 := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hx
    exact List.mem_range.mpr (by have := hn h hh; omega)
  suffices fits smallPrimes (List.range 186) = true by simp [no_fit] at this
  apply fits_of_subset hc hs
  intro p hp
  have ⟨hprime, hle⟩ :=
    (by decide : ∀ q ∈ smallPrimes, Nat.Prime q ∧ q ≤ 19) p hp
  have : NeZero p := ⟨hprime.ne_zero⟩
  obtain ⟨a, ha⟩ := hadm p hprime hle
  let r := a - (m : ZMod p)
  have hmiss (x : ℕ) (hx : x ∈ s) : x % p ≠ r.val := by
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hx
    intro he
    have he' : (((h - m).toNat : ℕ) : ZMod p) = r := by
      rw [← ZMod.natCast_zmod_val r, ← he, ← ZMod.val_natCast, ZMod.natCast_zmod_val]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (hmin h hh)), Int.cast_sub] at he'
    exact ha h hh (sub_left_inj.mp he')
  have hz : 0 ∈ s := mem_image.mpr ⟨m, hm, by simp⟩
  have h0 := hmiss 0 hz
  rw [Nat.zero_mod] at h0
  exact ⟨r.val, by omega, r.val_lt, hmiss⟩

/-- The diameter obstruction under the admissibility hypotheses of `dhl_40_2`. -/
theorem diameter_ge_186 (H : Finset ℤ) (hcard : H.card = 40)
    (hadm : ∀ p : ℕ, p.Prime → ∃ a : ZMod p, ∀ h ∈ H, (h : ZMod p) ≠ a) :
    ∃ x ∈ H, ∃ y ∈ H, 186 ≤ y - x :=
  diameter_ge_186_of_small_primes H hcard.ge fun p hp _ => hadm p hp

/-- Deleting any one of the eight conditions permits a strictly shorter set. -/
private def shortSet : ℕ → Finset ℕ
  | 2 => {0, 2, 5, 8, 9, 12, 14, 15, 17, 20, 23, 24, 27, 30, 33, 35,
           38, 42, 44, 47, 48, 50, 54, 57, 59, 63, 65, 68, 69, 72, 75, 77,
           78, 80, 83, 87, 89, 90, 92, 93}
  | 3 => {0, 4, 6, 8, 14, 18, 20, 26, 28, 30, 34, 36, 40, 44, 48, 50,
           54, 56, 58, 60, 64, 70, 74, 76, 78, 84, 86, 88, 96, 98, 104, 106,
           110, 114, 116, 118, 124, 126, 128, 130}
  | 5 => {0, 2, 6, 12, 18, 20, 24, 26, 30, 38, 42, 44, 48, 56, 60, 62,
           68, 72, 74, 80, 84, 86, 90, 96, 102, 104, 108, 110, 114, 116, 122, 126,
           128, 132, 138, 140, 146, 150, 152, 156}
  | 7 => {0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62,
           68, 72, 78, 80, 86, 90, 96, 98, 102, 108, 110, 116, 120, 122, 128, 132,
           138, 140, 146, 150, 152, 156, 158, 162}
  | 11 => {0, 2, 8, 12, 14, 18, 20, 32, 42, 44, 48, 50, 54, 60, 62, 68,
           72, 78, 84, 90, 92, 98, 102, 104, 110, 114, 120, 128, 132, 138, 140, 144,
           152, 158, 162, 168, 170, 174, 180, 182}
  | 13 => {0, 6, 8, 14, 20, 24, 26, 30, 36, 38, 44, 48, 50, 54, 66, 68,
           80, 84, 86, 96, 98, 104, 108, 110, 114, 120, 126, 128, 134, 138, 140, 146,
           150, 156, 164, 168, 170, 174, 176, 180}
  | 17 => {0, 2, 6, 12, 14, 20, 26, 30, 32, 36, 42, 44, 50, 54, 56, 72,
           74, 90, 92, 96, 102, 104, 110, 114, 116, 120, 126, 132, 134, 140, 144, 146,
           152, 156, 162, 170, 174, 176, 180, 182}
  | 19 => {0, 2, 6, 14, 20, 24, 26, 30, 36, 42, 44, 50, 54, 62, 66, 72,
           80, 84, 86, 92, 96, 104, 110, 114, 120, 126, 132, 134, 140, 146, 150, 152,
           156, 162, 164, 170, 174, 176, 180, 182}
  | _ => ∅

private theorem shortSet_spec : ∀ q ∈ range 20, Nat.Prime q →
    #(shortSet q) = 40 ∧ (∀ x ∈ shortSet q, x < 186) ∧
    ∀ p ∈ range 41, Nat.Prime p → p ≠ q →
      ∃ r ∈ range p, r ∉ (shortSet q).image (· % p) := by
  decide +kernel

private theorem shortSet_misses (q p : ℕ) (hq : q.Prime) (h19 : q ≤ 19)
    (hp : p.Prime) (hne : p ≠ q) :
    ∃ r : ZMod p, ∀ x ∈ shortSet q, (x : ZMod p) ≠ r := by
  obtain ⟨hc, _, h⟩ := shortSet_spec q (mem_range.mpr (by omega)) hq
  have miss : ∃ r ∈ range p, r ∉ (shortSet q).image (· % p) := by
    by_cases ht : p < 41
    · exact h p (mem_range.mpr ht) hp hne
    apply exists_mem_notMem_of_card_lt_card
    exact card_image_le.trans_lt (by rw [hc, card_range]; omega)
  obtain ⟨r, hr, hm⟩ := miss
  refine ⟨r, fun x hx he => hm (mem_image.mpr ⟨x, hx, ?_⟩)⟩
  rw [← ZMod.val_natCast, he, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hr)]

/-- A collection of prime residue tests forces diameter at least 186 for every
40-tuple if and only if it includes all the primes through 19. In particular, no
collection of tests at larger primes can replace even one of these eight. -/
theorem diameter_ge_186_iff (P : Set ℕ) :
    (∀ H : Finset ℤ, #H = 40 →
      (∀ p : ℕ, p.Prime → p ∈ P → ∃ a : ZMod p, ∀ h ∈ H, (h : ZMod p) ≠ a) →
      ∃ x ∈ H, ∃ y ∈ H, 186 ≤ y - x) ↔
    ∀ p : ℕ, p.Prime → p ≤ 19 → p ∈ P := by
  constructor
  · intro h q hq h19
    by_contra hqP
    obtain ⟨hc, hlt, _⟩ := shortSet_spec q (mem_range.mpr (by omega)) hq
    let H := (shortSet q).image (fun x : ℕ => (x : ℤ))
    have hcard : #H = 40 := by
      unfold H
      rw [card_image_of_injective _ Nat.cast_injective, hc]
    have hadm (p : ℕ) (hp : p.Prime) (hpP : p ∈ P) :
        ∃ a : ZMod p, ∀ x ∈ H, (x : ZMod p) ≠ a := by
      obtain ⟨r, hr⟩ := shortSet_misses q p hq h19 hp (by rintro rfl; contradiction)
      refine ⟨r, fun x hx => ?_⟩
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      rw [Int.cast_natCast]
      exact hr u hu
    obtain ⟨x, hx, y, hy, hxy⟩ := h H hcard hadm
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    have := hlt v hv
    omega
  · intro h H hc ha
    exact diameter_ge_186_of_small_primes H hc.ge fun p hp h19 => ha p hp (h p hp h19)

end PrimeGap186
