args <- commandArgs(trailingOnly=TRUE)
base <- normalizePath(args[1])
run <- normalizePath(args[2])
set.seed(20261202)
library(Rcpp)
library(RcppArmadillo)
library(MASS)
dyn.load(file.path(base,"Morpho","src",paste0("CVAdists",.Platform$dynlib.ext)))
source(file.path(base,"geomorph","geomorph.support.code.r"))
source(file.path(base,"geomorph","two.d.array.r"))
source(file.path(base,"geomorph","gpagen.r"))
historic <- file.path(base,"Morpho","R")
for (name in c("CVA.r","CVA.crova.r","CVAdists.r","classify.r","typprob.r","vecx.r","angle.calc.r"))
    source(file.path(historic,name))
slide <- c(2:15,17:29,32:44)
curves <- cbind(slide-1,slide,slide+1)
for (year in c(2017,2018)) {
    meta <- read.csv(file.path(run,paste0("labels-",year,".csv")))
    xyz <- as.matrix(read.table(file.path(run,paste0("coords-",year,".txt"))))
    n <- nrow(meta)
    a <- array(0,c(48,3,n),dimnames=list(NULL,NULL,meta$ID))
    for (i in 1:n) a[,,i] <- xyz[(48*(i-1)+1):(48*i),]
    result <- gpagen(a,curves=curves,print.progress=FALSE)
    mask <- meta$ecology!="Unknown"
    g <- factor(meta$ecology[mask])
    data <- result$coords[,,mask]
    primary <- CVA(data,g,rounds=1000,plot=FALSE)
    explicit <- CVA(data,g,rounds=1000,plot=FALSE,cv=TRUE)
    stopifnot(is.null(primary$CVcv),!is.null(explicit$CVcv))
    out <- data.frame(ID=meta$ID[mask],ecology=as.character(g),
         apparent=as.character(primary$class),leave_one_out=as.character(explicit$class))
    write.csv(out,file.path(run,paste0("historical-",year,".csv")),row.names=FALSE,quote=FALSE)
    cat(year,"apparent",sum(out$apparent==out$ecology),"jackknife",sum(out$leave_one_out==out$ecology),"of",nrow(out),"\n")
}
