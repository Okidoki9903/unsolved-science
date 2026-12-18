# Rebuilds tick_counts_by_tick.csv from the source repository (CC BY 4.0):
#   github.com/damselflywingz/tick_microbiome @ 380292189cf61c3bc915bbfb1e2792c2174cbce4
#   Paulson et al. 2023, Microbiol. Spectr., doi:10.1128/spectrum.01404-23
# Usage: Rscript make_tick_table.R <path to tick_microbiome/16S_microbiome/data> [existing csv to compare]
args <- commandArgs(trailingOnly = TRUE)
d <- args[1]
st <- readRDS(file.path(d, "seqtab.nochim_sep5_job10.RDS"))          # libraries x ASV sequences (DADA2)
colnames(st) <- paste0("ASV", seq_len(ncol(st)))                      # ASV1 = first column of the DADA2 table
meta <- read.delim(file.path(d, "samples20.txt"), stringsAsFactors = FALSE, check.names = FALSE)
meta <- meta[match(rownames(st), meta$Sample), ]
keep <- meta$Type != "Not_applicable"                                 # drops the 6 control libraries
tick <- paste0(meta$Subject, "_", meta$Whole_or_dissected)[keep]      # one unit per tick: replicates and tissues summed
pooled <- rowsum(st[keep, , drop = FALSE], group = tick)
pooled <- pooled[order(rownames(pooled), method = "radix"), colSums(pooled) > 0, drop = FALSE]
cat("ticks:", nrow(pooled), " ASVs:", ncol(pooled), " total reads:", sum(pooled), "\n")
if (length(args) >= 2) {
  ref <- as.matrix(read.csv(args[2], row.names = 1, check.names = FALSE))
  cat("identical to existing table (values, row and column order):",
      identical(dim(ref), dim(pooled)) && all(rownames(ref) == rownames(pooled)) && all(colnames(ref) == colnames(pooled)) && all(ref == pooled), "\n")
} else {
  write.csv(pooled, "tick_counts_by_tick.csv")
}

