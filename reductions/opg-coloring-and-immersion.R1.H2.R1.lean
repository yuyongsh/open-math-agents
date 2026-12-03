import OMAReductions.R_opg_coloring_and_immersion_R1

/-!
# Coloring and immersion for t ≥ 8

The first step isolates a known theorem about a critical vertex of degree t-1.
See Abu-Khzam and Langston, Graph Coloring and the Immersion Order, Corollary 2.
The second step asks about vertex-critical graphs with minimum degree at least t.
To prove sufficiency, take a smallest induced subgraph which cannot be (t-1)-colored.
Its chromatic number is exactly t. The two steps cover its possible minimum degrees,
and its immersion lifts to the original graph by the induced embedding.
-/

namespace OMA.R_opg_coloring_and_immersion_R1_H2_R1

open SimpleGraph
open OMA.S_opg_coloring_and_immersion
open scoped Classical

/-- A critical vertex with at most n neighbors supplies n+1 branch vertices. -/
def H1 : Prop :=
  ∀ (n : ℕ), 8 ≤ n + 1 → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (v : V),
    ¬ G.Colorable n → (G.induce {w | w ≠ v}).Colorable n →
    Nat.card (G.neighborSet v) ≤ n → ImmersesComplete G (n + 1)

/-- The remaining vertex-critical graphs have minimum degree at least their chromatic number. -/
def H2 : Prop :=
  ∀ (n : ℕ), 8 ≤ n + 1 → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.chromaticNumber = ((n + 1 : ℕ) : ℕ∞) →
    (∀ v : V, (G.induce {w | w ≠ v}).Colorable n) →
    (∀ v : V, n + 1 ≤ Nat.card (G.neighborSet v)) → ImmersesComplete G (n + 1)

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {n t : ℕ}

/-- An injective graph homomorphism transports all branch paths, including their edge disjointness. -/
private theorem immerses_of_injective_hom (f : H →g G) (hf : Function.Injective f)
    (h : ImmersesComplete H t) : ImmersesComplete G t := by
  obtain ⟨b, hb, P, hp, hd⟩ := h
  refine ⟨f ∘ b, hf.comp hb, fun i j => (P i j).map f,
    fun i j hlt => (Walk.isPath_map_iff_of_injective hf).mpr (hp i j hlt), ?_⟩
  intro i j k l hij hkl hne
  rw [Walk.edges_map, Walk.edges_map]
  apply List.disjoint_left.mpr
  intro e he he'
  obtain ⟨a, ha, hfa⟩ := List.mem_map.mp he
  obtain ⟨a', ha', hfa'⟩ := List.mem_map.mp he'
  have heq : a = a' := Sym2.map.injective hf (hfa.trans hfa'.symm)
  exact List.disjoint_left.mp (hd i j k l hij hkl hne) ha (heq.symm ▸ ha')

/-- Take a smallest induced subgraph which cannot be colored with n colors. -/
private theorem exists_critical_induced [Fintype V] (hn : ¬ G.Colorable n) :
    ∃ s : Finset V, let K := G.induce (s : Set V)
      ¬ K.Colorable n ∧ ∀ v : s, (K.induce {w | w ≠ v}).Colorable n := by
  classical
  let bad (k : ℕ) := ∃ s : Finset V, s.card = k ∧ ¬ (G.induce (s : Set V)).Colorable n
  have ex : ∃ k, bad k := by
    refine ⟨Finset.univ.card, Finset.univ, rfl, fun hc => hn ?_⟩
    exact hc.of_hom ⟨fun x => ⟨x, Finset.mem_univ x⟩, fun h => h⟩
  obtain ⟨s, hs, hbad⟩ := Nat.find_spec ex
  refine ⟨s, hbad, ?_⟩
  intro v
  have hlt : (s.erase v.val).card < Nat.find ex := hs ▸ Finset.card_erase_lt_of_mem v.property
  have small : (G.induce (↑(s.erase v.val) : Set V)).Colorable n := by
    by_contra hh
    exact Nat.find_min ex hlt ⟨s.erase v.val, rfl, hh⟩
  apply small.of_hom
  exact ⟨fun w => ⟨w.1.1, Finset.mem_erase.mpr
    ⟨fun hv => w.2 (Subtype.ext hv), w.1.property⟩⟩, fun h => h⟩

private theorem colorable_succ_of_deletion (v : V)
    (hc : (G.induce {w | w ≠ v}).Colorable n) : G.Colorable (n + 1) := by
  classical
  obtain ⟨d⟩ := hc
  let f (w : V) : Fin (n + 1) := if h : w = v then Fin.last n else (d ⟨w, h⟩).castSucc
  refine ⟨Coloring.mk f ?_⟩
  intro x y hxy
  by_cases hx : x = v <;> by_cases hy : y = v
  · exact (hxy.ne (hx.trans hy.symm)).elim
  · simpa only [f, dif_pos hx, dif_neg hy] using (Fin.castSucc_ne_last (d ⟨y, hy⟩)).symm
  · simpa only [f, dif_neg hx, dif_pos hy] using Fin.castSucc_ne_last (d ⟨x, hx⟩)
  · have hd := @Coloring.valid _ _ _ d ⟨x, hx⟩ ⟨y, hy⟩ hxy
    exact fun h => hd (Fin.castSucc_injective n (by simpa only [f, dif_neg hx, dif_neg hy] using h))

private theorem chromatic_eq_of_critical (hn : ¬ G.Colorable n)
    (hdel : ∀ v : V, (G.induce {w | w ≠ v}).Colorable n) :
    G.chromaticNumber = ((n + 1 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · by_cases hv : Nonempty V
    · obtain ⟨v⟩ := hv
      exact (colorable_succ_of_deletion v (hdel v)).chromaticNumber_le
    · let _ : IsEmpty V := not_nonempty_iff.mp hv
      exact (hn ⟨Coloring.ofIsEmpty⟩).elim
  · apply le_chromaticNumber_iff_colorable.mpr
    intro m hm
    by_contra! hlt
    exact hn (hm.mono (by omega))

theorem main : H1 → H2 → OMA.R_opg_coloring_and_immersion_R1.H2 := by
  intro hlow hhigh t ht V _ G hχ
  cases t with
  | zero => omega
  | succ n =>
    have hn : ¬ G.Colorable n := by
      intro hc
      have hle : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := hχ.trans hc.chromaticNumber_le
      exact Nat.not_succ_le_self n (Nat.cast_le.mp hle)
    obtain ⟨s, hs, hdel⟩ := exists_critical_induced hn
    let K := G.induce (s : Set V)
    have hK : ImmersesComplete K (n + 1) := by
      by_cases high : ∀ w : s, n + 1 ≤ Nat.card (K.neighborSet w)
      · exact hhigh n ht s K (chromatic_eq_of_critical hs hdel) hdel high
      · obtain ⟨w, hw⟩ := Classical.not_forall.mp high
        exact hlow n ht s K w hs (hdel w) (Nat.le_of_lt_succ (Nat.lt_of_not_ge hw))
    exact immerses_of_injective_hom (Embedding.induce (s : Set V)).toHom Subtype.val_injective hK

end OMA.R_opg_coloring_and_immersion_R1_H2_R1
