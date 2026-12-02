using System;
using System.Collections.Generic;
using System.IO;

// Direct literal frame census before the source's non-isolated signature pruning.
class Audit {
  static int m,n,c,top,clock,failures,seen,passedTable,passedDavies,sourceExtras;
  static int[] L,R,W,G,T,tag;
  static bool[] V;
  static HashSet<long> reported = new HashSet<long>();
  static int a,d,active;
  static bool Bit(int x,int i){return (x&(1<<i))!=0;}
  static void Original(int x,int y){
    for(int i=0;i<c;i++){V[i]=Bit(x,i);V[2*c-i]=Bit(y,i);}
    V[c]=true;
  }
  static void Visits(){
    L[0]=0; R[0]=top;
    for(int i=1;i<active;i++){
      if(V[i-1]){R[i]=R[i-1]; L[i]=R[i]-W[i];}
      else {L[i]=L[i-1]; R[i]=L[i]+W[i];}
    }
  }
  static bool Mark(int x){if(x<0||x>top||tag[x]==clock)return false;tag[x]=clock;return true;}
  static bool ValidRail(){
    clock++;
    if(!Mark(0)||!Mark(top))return false;
    for(int i=1;i<active;i++)if(!Mark(V[i-1]?L[i]:R[i]))return false;
    for(int i=0;i<active;i++)if(!Mark(T[i]))return false;
    return true;
  }
  static bool Table(bool turn){
    active=n;
    for(int i=0;i<n;i++){
      if(i<m-1){W[i]=12*m-i;G[i]=4*m-3-2*i;}
      else if(i==m-1){W[i]=11*m+1-(turn?1:0);G[i]=1;}
      else if(i<c-1){W[i]=12*m-1-i;G[i]=4*m-3-2*i;}
      else if(i==c-1){W[i]=10*m+1;G[i]=2*m-1;}
      else if(i==c){W[i]=10*m;G[i]=4*m-1;}
      else {int j=i-c-1;W[i]=8*m+1-j;G[i]=4*m-2*j;}
    }
    Visits();
    for(int i=0;i<n;i++){
      bool high=(i<c-1 && L[i]+G[i]>L[c+1]-2)||i==c;
      T[i]=high?R[i]-G[i]:L[i]+G[i];
      if(i==m-1)T[i]=turn?(V[i-1]?L[i]-1:R[i]+1):(V[i]?L[i]+1:R[i]-1);
    }
    return ValidRail();
  }
  static bool Davies(){
    for(int i=0;i<n;i++){
      if(i==0){W[i]=12*m;G[i]=1;}
      else if(i<m){W[i]=12*m-1-i;G[i]=4*m-1-2*i;}
      else if(i==m){W[i]=11*m-1;G[i]=4*m-1;}
      else if(i<2*m){W[i]=12*m-1-i;G[i]=4*m-2*i;}
      else if(i==2*m){W[i]=10*m-1;G[i]=4*m;}
      else if(i==2*m+1){W[i]=8*m;G[i]=2*m;}
      else {int j=i-2*m-1;W[i]=8*m-j-(j>=m?1:0);G[i]=4*m-2*j-(j>=m?1:0);}
    }
    active=n-d;
    for(int i=0;i<active-1;i++)V[i]=!V[i<=c?i:i+d];
    Visits();int F=2*m+1,u=L[2*m];
    for(int i=0;i<active;i++){
      bool high=i>0 && i<=F && (i==m||i>=2*m||L[i]+G[i]>u+2*m-2);
      T[i]=high?R[i]-G[i]:L[i]+G[i];
      if(i==0)T[i]=V[0]?1:top-1;
    }
    for(int i=0;i<F;i++)if(T[i]==T[F]){
       T[F]=L[F]+G[F];for(int j=F+1;j<active;j++)if(T[j]==T[F])T[j]=R[j]-G[j];break;
    }
    if(!ValidRail())return false;
    for(int j=active;j<n;j++)if(!Mark(u+W[j])||!Mark(u+G[j]))return false;
    return true;
  }
  static int Trailing(int x){int i=c;while(i>0&&Bit(x,i-1))i--;return c-i;}
  static void Main(string[] args){
    m=int.Parse(args[0]);n=4*m;c=2*m-1;top=3*n;
    L=new int[n];R=new int[n];W=new int[n];G=new int[n];T=new int[n];V=new bool[n-1];tag=new int[top+1];
    foreach(string line in File.ReadAllLines(args[1])){
      string[] f=line.Split(' ');reported.Add(((long)int.Parse(f[0])<<c)+int.Parse(f[1]));
    }
    int[] len=new int[1<<c];for(int i=0;i<len.Length;i++)len[i]=Trailing(i);
    for(int x=0;x<len.Length;x++){
      a=len[x];if(a==0)continue;
      for(int y=0;y<len.Length;y++){
        d=len[y];if(d>a)continue;
        seen++;Original(x,y);
        if(Table(false)||Table(true)){passedTable++;continue;}
        if(Davies()){passedDavies++;continue;}
        long code=((long)x<<c)+y;
        if(!reported.Remove(code))throw new Exception("Unreported literal failure "+x+" "+y);
        failures++;
      }
    }
    sourceExtras=reported.Count;
    Console.WriteLine("m={0} input={1} ordinary={2} Davies={3} literalFailures={4} extraListed={5}",m,seen,passedTable,passedDavies,failures,sourceExtras);
  }
}
